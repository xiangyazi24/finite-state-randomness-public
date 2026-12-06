module
public import Agafonov.Algthermo.StorageGibbs.BoundedRegisterEvaluator
@[expose] public section

/-!
# A terminating register program for each computable tape

The producer in Proposition 7.4 of the half-barrier paper searches
the fuel of a fixed bounded evaluator, preserves the input rank
register and returns the next digit.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage Holzer

noncomputable section

/-- The two numerical arguments to the bounded evaluator are the tape
index and the fuel, in that order. -/
def digitEvalArgs (n k : ℕ) : List.Vector ℕ 2 :=
  List.Vector.cons n (List.Vector.cons k List.Vector.nil)

private theorem digitEvalArgs_ofFn (f : Fin 2 → ℕ) :
    List.Vector.ofFn f = digitEvalArgs (f 0) (f 1) := by
  ext i
  fin_cases i
  · rfl
  · rfl

/-- Searching for successful fuel gives a finite register program for
the digit function of every computable tape. -/
theorem registerEvaluates_computableTape (x : Tape) (h : Computable (fun n => (x n).val)) :
    RegisterEvaluates (fun v : List.Vector ℕ 1 => (x v.head).val) := by
  classical
  obtain ⟨c,hc⟩ := exists_digitCode x h
  obtain ⟨kG,G⟩ := registerEvaluates_digitFuelGuard c
  obtain ⟨kV,V⟩ := registerEvaluates_digitFuelValue c
  let k := max kG kV
  refine ⟨2+k, fun R arg dst work harg hwork hdst => ?_⟩
  let locals : Fin 2 ↪ Fin R := (Fin.castAddEmb k).trans work
  let buffer : Fin k ↪ Fin R := (Fin.natAddEmb 2).trans work
  let fuel := locals 0
  let guard := locals 1
  have hfg : fuel ≠ guard := fun h => (show (0 : Fin 2) ≠ 1 by decide) (locals.injective h)
  have hdf : dst ≠ fuel := hdst _
  have hdg : dst ≠ guard := hdst _
  have hif : arg 0 ≠ fuel := hwork 0 _
  have hig : arg 0 ≠ guard := hwork 0 _
  have hsep (i : Fin 2) (j : Fin k) : locals i ≠ buffer j := by
    intro h
    have he := congrArg Fin.val (work.injective h)
    change i.val = 2+j.val at he
    omega
  let wG := (Fin.castLEEmb (show kG ≤ k from le_max_left _ _)).trans buffer
  let wV := (Fin.castLEEmb (show kV ≤ k from le_max_right _ _)).trans buffer
  let inputs : Fin 2 → Fin R := Fin.cases (arg 0) (fun _ => fuel)
  have hinput0 : inputs 0 = arg 0 := rfl
  have hinput1 : inputs 1 = fuel := by
    rw [← Fin.succ_zero_eq_one (n := 0)]
    rfl
  have hgArg (i : Fin 2) : inputs i ≠ guard :=
    Fin.cases hig (fun _ => hfg) i
  have hvArg (i : Fin 2) : inputs i ≠ dst :=
    Fin.cases (harg 0) (fun _ => hdf.symm) i
  obtain ⟨test,htest⟩ := G R inputs guard wG hgArg
    (by intro i j; exact Fin.cases (hwork 0 _) (fun _ => hsep 0 _) i)
    (fun _ => hsep 1 _)
  obtain ⟨value,hvalue⟩ := V R inputs dst wV hvArg
    (by intro i j; exact Fin.cases (hwork 0 _) (fun _ => hsep 0 _) i)
    (fun _ => hdst _)
  let step := RMCmd.seq (.inc fuel) test
  refine ⟨.seq test (.seq (.whileNZ guard step) (.seq value (clearRegister fuel))), fun s hs => ?_⟩
  let n := s (arg 0)
  let a := (x n).val
  obtain ⟨K,_,hK,hbefore⟩ := leastDigitFuel c n a (hc n)
  let S (j : ℕ) := Function.update (Function.update s fuel j) guard
    (digitFuelGuard c (digitEvalArgs n j))
  have hsFuel : s fuel = 0 := hs _
  have hsGuard : s guard = 0 := hs _
  have hGuardAtFuel : digitFuelGuard c (digitEvalArgs n K) = 0 := by
    simp [digitFuelGuard,digitEvalAt,digitEvalArgs,hK]
  have hGuardBefore (j : ℕ) (hj : j < K) : digitFuelGuard c (digitEvalArgs n j) = 1 := by
    simp [digitFuelGuard,digitEvalAt,digitEvalArgs,hbefore j hj]
  have hInit : RunsLarge test s (S 0) := by
    have hargs : List.Vector.ofFn (s ∘ inputs) = digitEvalArgs n 0 := by
      rw [digitEvalArgs_ofFn]
      simp [hinput0,hinput1,n,hsFuel]
    have H := htest s (fun _ => hs _)
    rw [hargs] at H
    have h0 : Function.update s fuel 0 = s := by rw [← hsFuel, Function.update_eq_self]
    simpa only [S,h0] using H
  have hLoop : RunsLarge (.whileNZ guard step) (S 0) (S K) := by
    refine RunsLarge.countedLoop K S (by simp [S,hGuardAtFuel]) (fun j hj => ?_) ?_
    · simp [S,hGuardBefore j hj]
    · intro j hj
      let s' := Function.update (S j) fuel (j+1)
      have hinc : RunsLarge (.inc fuel) (S j) s' := by
        refine ⟨j+1, fun W hW => ?_⟩
        have hf : S j fuel = j := by simp [S,hfg]
        have h := registerRun.inc (B := 1) (W := W) (M := 0) (S := 0) (r := fuel) (x := S j)
          (by rw [hf]; omega)
        simpa [s',hf] using h
      have hargs : List.Vector.ofFn (s' ∘ inputs) = digitEvalArgs n (j+1) := by
        rw [digitEvalArgs_ofFn]
        simp [s',hinput0,hinput1,S,n,hif,hig]
      have hz (i : Fin kG) : s' (wG i) = 0 := by
        have hf : wG i ≠ fuel := (hsep 0 _).symm
        have hg : wG i ≠ guard := (hsep 1 _).symm
        simp only [s', S, Function.update_of_ne hf, Function.update_of_ne hg]
        exact hs _
      have H := htest s' hz
      rw [hargs] at H
      have he : Function.update s' guard (digitFuelGuard c (digitEvalArgs n (j+1))) = S (j+1) := by
        simp only [s', S, Function.update_comm hfg.symm (digitFuelGuard c (digitEvalArgs n j))
          (j+1) (Function.update s fuel j), Function.update_idem]
      rw [he] at H
      exact hinc.seq H
  have hargsAtFuel : List.Vector.ofFn (S K ∘ inputs) = digitEvalArgs n K := by
    rw [digitEvalArgs_ofFn]
    simp [S,hinput0,hinput1,n,hif,hig,hfg]
  have hzAtFuel (i : Fin kV) : S K (wV i) = 0 := by
    have hf : wV i ≠ fuel := (hsep 0 _).symm
    have hg : wV i ≠ guard := (hsep 1 _).symm
    simp only [S, Function.update_of_ne hf, Function.update_of_ne hg]
    exact hs _
  have hVal := hvalue (S K) hzAtFuel
  have hresult : digitFuelValue c (digitEvalArgs n K) = a := by
    simp [digitFuelValue,digitEvalAt,digitEvalArgs,a,hK]
  rw [hargsAtFuel,hresult] at hVal
  have hEnd : RunsLarge (clearRegister fuel) (Function.update (S K) dst a) (Function.update s dst a) := by
    have hf : Function.update s fuel K guard = 0 :=
      (Function.update_of_ne hfg.symm _ _).trans hsGuard
    have hg : S K = Function.update s fuel K := by
      simp only [S, hGuardAtFuel]
      rw [← hf, Function.update_eq_self]
    have h0 : Function.update s fuel 0 = s := by rw [← hsFuel, Function.update_eq_self]
    have he : Function.update (Function.update (S K) dst a) fuel 0 = Function.update s dst a := by
      rw [hg, Function.update_comm hdf a 0 (Function.update s fuel K), Function.update_idem, h0]
    exact ⟨0,fun _ _ => by rw [← he]; exact clrR_run _ _⟩
  have hin : (List.Vector.ofFn (s ∘ arg)).head = n := by simp [n,List.Vector.head_ofFn]
  simpa only [hin, a] using hInit.seq (hLoop.seq (hVal.seq hEnd))

end

end Agafonov.Algthermo.StorageGibbs
