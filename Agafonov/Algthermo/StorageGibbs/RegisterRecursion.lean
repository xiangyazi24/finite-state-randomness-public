module
public import Agafonov.Algthermo.StorageGibbs.RegisterComposition
@[expose] public section

/-!
# Primitive recursion in register programs

An accumulator register, countdown and index implement the
primitive-recursion constructor used in Proposition 7.4 of the
half-barrier paper.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Holzer

noncomputable section

private theorem vectorTail_ofFn {α : Type*} {n : ℕ} (f : Fin (n+1) → α) :
    (List.Vector.ofFn f).tail = List.Vector.ofFn (fun j => f j.succ) := by
  apply List.Vector.ext
  intro j
  exact (List.Vector.get_tail_succ _ _).trans ((List.Vector.get_ofFn f j.succ).trans
    (List.Vector.get_ofFn (fun i : Fin n => f i.succ) j).symm)

private theorem vectorOfFn_cons {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) :
    List.Vector.ofFn (Fin.cases a f) = List.Vector.cons a (List.Vector.ofFn f) := by
  ext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

/-- Primitive recursion uses the destination as its accumulator and
three fixed private registers for countdown, index and temporary result. -/
theorem registerEvaluates_prec {n : ℕ} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n+2) → ℕ} (hf : RegisterEvaluates f) (hg : RegisterEvaluates g) :
    RegisterEvaluates (fun v : List.Vector ℕ (n+1) =>
      v.head.rec (f v.tail) (fun i a => g (List.Vector.cons i (List.Vector.cons a v.tail)))) := by
  classical
  obtain ⟨kF, F⟩ := hf
  obtain ⟨kG, G⟩ := hg
  let k := max kF kG
  refine ⟨3+k, fun R arg dst work harg hwork hdst => ?_⟩
  let locals : Fin 3 ↪ Fin R := (Fin.castAddEmb k).trans work
  let buffer : Fin k ↪ Fin R := (Fin.natAddEmb 3).trans work
  let cnt := locals 0
  let idx := locals 1
  let tmp := locals 2
  have hci : cnt ≠ idx := fun h => (show (0 : Fin 3) ≠ 1 by decide) (locals.injective h)
  have hct : cnt ≠ tmp := fun h => (show (0 : Fin 3) ≠ 2 by decide) (locals.injective h)
  have hit : idx ≠ tmp := fun h => (show (1 : Fin 3) ≠ 2 by decide) (locals.injective h)
  have hdc : dst ≠ cnt := hdst _
  have hdi : dst ≠ idx := hdst _
  have hdt : dst ≠ tmp := hdst _
  have hsep (i : Fin 3) (j : Fin k) : locals i ≠ buffer j := by
    intro h
    have he := congrArg Fin.val (work.injective h)
    change i.val = 3+j.val at he
    omega
  let wF := (Fin.castLEEmb (show kF ≤ k from le_max_left _ _)).trans buffer
  let wG := (Fin.castLEEmb (show kG ≤ k from le_max_right _ _)).trans buffer
  let tailArg : Fin n → Fin R := fun j => arg j.succ
  let stepArg : Fin (n+2) → Fin R := Fin.cases idx (Fin.cases dst tailArg)
  obtain ⟨callF, hF⟩ := F R tailArg dst wF (fun i => harg i.succ)
    (fun i j => hwork i.succ _) (fun j => hdst _)
  obtain ⟨callG, hG⟩ := G R stepArg tmp wG
    (by intro i; refine Fin.cases hit (fun i => ?_) i
        exact Fin.cases hdt (fun j => hwork j.succ _) i)
    (by intro i j; refine Fin.cases (hsep 1 _) (fun i => ?_) i
        exact Fin.cases (hdst _) (fun l => hwork l.succ _) i)
    (fun _ => hsep 2 _)
  let init := RMCmd.seq (copyRegister (arg 0) cnt tmp) callF
  let body := RMCmd.seq callG (.seq (clearRegister dst) (.seq (moveRegister tmp dst) (.seq (.inc idx) (.dec cnt))))
  refine ⟨.seq init (.seq (.whileNZ cnt body) (clearRegister idx)), fun s hs => ?_⟩
  let A := s (arg 0)
  let v := List.Vector.ofFn (s ∘ tailArg)
  let recur (j : ℕ) : ℕ :=
    j.rec (f v) (fun i a => g (List.Vector.cons i (List.Vector.cons a v)))
  let S (j : ℕ) := Function.update (Function.update (Function.update s cnt (A-j)) idx j) dst (recur j)
  have sIdx : s idx = 0 := hs _
  have sCnt : s cnt = 0 := hs _
  have sTmp : s tmp = 0 := hs _
  have Sarg (j : ℕ) (i : Fin n) : S j (tailArg i) = s (tailArg i) := by
    simp [S, tailArg, Function.update_of_ne, harg, hwork, cnt, idx, locals]
  have Sidx (j : ℕ) : S j idx = j := by simp [S,hdi.symm]
  have Scnt (j : ℕ) : S j cnt = A-j := by simp [S,hci,hdc.symm]
  have Stmp (j : ℕ) : S j tmp = 0 := by simp [S,hct.symm,hit.symm,hdt.symm,sTmp]
  have Sdst (j : ℕ) : S j dst = recur j := by simp [S]
  have hInit : RunsLarge init s (S 0) := by
    have hcopy : RunsLarge (copyRegister (arg 0) cnt tmp) s (Function.update s cnt A) :=
      ⟨A, fun _ hW => copyR_run _ _ _ _ (hwork 0 _) (hwork 0 _) hct sTmp hW⟩
    let s' := Function.update s cnt A
    have hf0 (l : Fin kF) : s' (wF l) = 0 := by
      exact (Function.update_of_ne (Ne.symm (hsep 0 _)) A s).trans (hs _)
    have hF' := hF s' hf0
    have harg' : List.Vector.ofFn (s' ∘ tailArg) = v := by
      apply congrArg List.Vector.ofFn
      funext i
      exact Function.update_of_ne (hwork i.succ _) _ _
    rw [harg'] at hF'
    have hsidx : s' idx = 0 := by simp [s',hci.symm,sIdx]
    have he : Function.update s' idx 0 = s' := by
      rw [← hsidx, Function.update_eq_self]
    have hInitState : S 0 = Function.update s' dst (f v) := by
      change Function.update (Function.update (Function.update s cnt (A-0)) idx 0) dst (f v) = _
      rw [Nat.sub_zero]
      change Function.update (Function.update s' idx 0) dst (f v) = _
      rw [he]
    rw [hInitState]
    exact hcopy.seq hF'
  have hLoop : RunsLarge (.whileNZ cnt body) (S 0) (S A) := by
    apply RunsLarge.countedLoop A S
    · simp [Scnt]
    · intro j hj
      exact (Scnt j).symm ▸ Nat.sub_pos_of_lt hj
    · intro j hj
      let b := recur (j+1)
      let t := Function.update (S j) tmp b
      let u := Function.update t dst 0
      let v' := Function.update (Function.update u tmp 0) dst b
      let v'' := Function.update v' idx (j+1)
      have hz (l : Fin kG) : S j (wG l) = 0 := by
        have hld : wG l ≠ dst := (hdst _).symm
        have hli : wG l ≠ idx := (hsep 1 _).symm
        have hlc : wG l ≠ cnt := (hsep 0 _).symm
        simp only [S, Function.update_of_ne hld, Function.update_of_ne hli, Function.update_of_ne hlc]
        exact hs _
      have hargsG : List.Vector.ofFn (S j ∘ stepArg) =
          List.Vector.cons j (List.Vector.cons (recur j) v) := by
        have he : S j ∘ stepArg = Fin.cases j (Fin.cases (recur j) (s ∘ tailArg)) := by
          funext i
          refine Fin.cases ?_ (fun i => ?_) i
          · exact Sidx j
          · exact Fin.cases (Sdst j) (Sarg j) i
        rw [he, vectorOfFn_cons, vectorOfFn_cons]
      have hg' := hG (S j) hz
      rw [hargsG] at hg'
      have hc : RunsLarge (clearRegister dst) t u := ⟨0, fun _ _ => clrR_run _ _⟩
      have hm : RunsLarge (moveRegister tmp dst) u v' := by
        refine ⟨b, fun W hW => ?_⟩
        have hu : u tmp + u dst ≤ W := by simpa [u,t,hdt.symm] using hW
        have h := moveR_run (B := 1) (W := W) (M := 0) (S := 0) tmp dst u hdt.symm hu
        simpa [u,t,v',hdt.symm] using h
      have hi : RunsLarge (.inc idx) v' v'' := by
        have hv : v' idx = j := by simp [v',u,t,hdi.symm,hit,Sidx]
        exact ⟨j+1, fun W hW => by
          have h := registerRun.inc (B := 1) (W := W) (M := 0) (S := 0) (r := idx) (x := v')
            (by rw [hv]; omega)
          simpa [v'',hv] using h⟩
      have hd : RunsLarge (.dec cnt) v'' (S (j+1)) := by
        have he : Function.update v'' cnt (v'' cnt-1) = S (j+1) := by
          have hsub : A-j-1 = A-(j+1) := by omega
          have hvCnt : v'' cnt = A-j := by
            simp only [v'', v', u, t, Function.update_of_ne hci, Function.update_of_ne hct,
              Function.update_of_ne hdc.symm, Scnt]
          funext i
          by_cases hic : i = cnt
          · subst i
            simp only [Function.update_self, hvCnt, Scnt, hsub]
          by_cases hii : i = idx
          · subst i
            simp only [Function.update_of_ne hic, Sidx, v'', Function.update_self]
          by_cases hid : i = dst
          · subst i
            simp only [Function.update_of_ne hic, Function.update_of_ne hii, Sdst,
              v'', v', Function.update_self]
            rfl
          by_cases hitmp : i = tmp
          · subst i
            simp only [Function.update_of_ne hic, Function.update_of_ne hii,
              Function.update_of_ne hid, Stmp, v'', v', Function.update_self]
          · simp only [S, v'', v', u, t, Function.update_of_ne hic, Function.update_of_ne hii,
              Function.update_of_ne hid, Function.update_of_ne hitmp]
        exact ⟨0, fun _ _ => by rw [← he]; exact registerRun.dec _ _⟩
      exact hg'.seq (hc.seq (hm.seq (hi.seq hd)))
  have hEnd : RunsLarge (clearRegister idx) (S A) (Function.update s dst (recur A)) := by
    refine ⟨0, fun _ _ => ?_⟩
    have he : Function.update (S A) idx 0 = Function.update s dst (recur A) := by
      have hc0 : Function.update s cnt 0 = s := by rw [← sCnt, Function.update_eq_self]
      have hi0 : Function.update s idx 0 = s := by rw [← sIdx, Function.update_eq_self]
      change Function.update (Function.update (Function.update (Function.update s cnt (A-A)) idx A)
        dst (recur A)) idx 0 = _
      rw [Nat.sub_self, hc0, Function.update_comm hdi (recur A) 0 (Function.update s idx A),
        Function.update_idem, hi0]
    rw [← he]
    exact clrR_run _ _
  have hin : (List.Vector.ofFn (s ∘ arg)).head = A := by simp [A, List.Vector.head_ofFn]
  have hout : (List.Vector.ofFn (s ∘ arg)).tail = v := vectorTail_ofFn _
  simpa only [hin, hout, recur] using hInit.seq (hLoop.seq hEnd)

end

end Agafonov.Algthermo.StorageGibbs
