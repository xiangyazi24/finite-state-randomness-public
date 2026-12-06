module
public import Agafonov.Algthermo.StorageGibbs.RegisterEvaluation
public import Mathlib.Data.Fin.Embedding
@[expose] public section

/-!
# Composition of source register evaluations

Finite register programs in Proposition 7.4 of the half-barrier paper
pass arguments through a temporary bank. Each call preserves all
registers outside its result, so the next call can reuse the same work bank.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Holzer
open scoped BigOperators

noncomputable section

private def regSequence {R : ℕ} (command : ℕ → RMCmd R 0) : ℕ → RMCmd R 0
  | 0 => .skip
  | n+1 => .seq (regSequence command n) (command n)

private theorem regSequence_runs {R : ℕ} (command : ℕ → RMCmd R 0) (n : ℕ)
    (s : ℕ → Fin R → ℕ)
    (h : ∀ i < n, RunsLarge (command i) (s i) (s (i+1))) :
    RunsLarge (regSequence command n) (s 0) (s n) := by
  induction n with
  | zero => exact ⟨0, fun _ _ => registerRun.skip _⟩
  | succ n ih => exact (ih (fun i hi => h i (by omega))).seq (h n (by omega))

private def registerBank {R m : ℕ} (bank : Fin m ↪ Fin R) (s : Fin R → ℕ)
    (v : Fin m → ℕ) (t : ℕ) (i : Fin R) : ℕ :=
  if h : ∃ j : Fin m, bank j = i ∧ j.val < t then v h.choose else s i

private theorem registerBank_read {R m : ℕ} (bank : Fin m ↪ Fin R) (s : Fin R → ℕ)
    (v : Fin m → ℕ) {t : ℕ} (i : Fin m) (hi : i.val < t) :
    registerBank bank s v t (bank i) = v i := by
  unfold registerBank
  have h : ∃ j : Fin m, bank j = bank i ∧ j.val < t := ⟨i,rfl,hi⟩
  rw [dite_eq_left h, bank.injective h.choose_spec.1]

private theorem registerBank_out {R m : ℕ} (bank : Fin m ↪ Fin R) (s : Fin R → ℕ)
    (v : Fin m → ℕ) (t : ℕ) (i : Fin R) (h : ∀ j, bank j ≠ i) :
    registerBank bank s v t i = s i := by
  unfold registerBank
  rw [dite_eq_right (by rintro ⟨j,hj,_⟩; exact h j hj)]

private theorem registerBank_succ {R m : ℕ} (bank : Fin m ↪ Fin R) (s : Fin R → ℕ)
    (v : Fin m → ℕ) (j : Fin m) :
    registerBank bank s v (j.val+1) =
      Function.update (registerBank bank s v j.val) (bank j) (v j) := by
  funext i
  by_cases hi : i = bank j
  · subst i
    rw [Function.update_self, registerBank_read bank s v j (Nat.lt_succ_self _)]
  · rw [Function.update_of_ne hi]
    unfold registerBank
    have he : (∃ k : Fin m, bank k = i ∧ k.val < j.val+1) ↔
        (∃ k : Fin m, bank k = i ∧ k.val < j.val) := by
      constructor
      · rintro ⟨k,hk,hlt⟩
        refine ⟨k,hk,?_⟩
        have hne : k.val ≠ j.val := fun h => hi (hk.symm.trans (congrArg bank (Fin.ext h)))
        omega
      · rintro ⟨k,hk,hlt⟩
        exact ⟨k,hk,by omega⟩
    by_cases h : ∃ k : Fin m, bank k = i ∧ k.val < j.val
    · rw [dite_eq_left (he.mpr h), dite_eq_left h]
      congr 1
      exact bank.injective ((he.mpr h).choose_spec.1.trans h.choose_spec.1.symm)
    · rw [dite_eq_right (fun h' => h (he.mp h')), dite_eq_right h]

private theorem registerBank_empty {R m : ℕ} (bank : Fin m ↪ Fin R) (s : Fin R → ℕ)
    (v : Fin m → ℕ) : registerBank bank s v 0 = s := by
  funext i
  simp [registerBank]

/-- Composition evaluates each child into a temporary argument slot,
then clears the slots after evaluating the parent. -/
theorem registerEvaluates_comp {n m : ℕ} {f : List.Vector ℕ m → ℕ}
    {g : Fin m → List.Vector ℕ n → ℕ}
    (hf : RegisterEvaluates f) (hg : ∀ i, RegisterEvaluates (g i)) :
    RegisterEvaluates (fun v => f (List.Vector.ofFn (fun i => g i v))) := by
  classical
  obtain ⟨kF, F⟩ := hf
  choose kG G using hg
  let k := max kF (∑ i, kG i)
  refine ⟨m+k, fun R arg dst work harg hwork hdst => ?_⟩
  let bank : Fin m ↪ Fin R := (Fin.castAddEmb k).trans work
  let buffer : Fin k ↪ Fin R := (Fin.natAddEmb m).trans work
  have hdisj (i : Fin m) (j : Fin k) : bank i ≠ buffer j := by
    intro h
    have he := congrArg Fin.val (work.injective h)
    change i.val = m+j.val at he
    omega
  have hbase (i : Fin m) : bank i ≠ dst := Ne.symm (hdst _)
  let sub (l : ℕ) (hl : l ≤ k) : Fin l ↪ Fin R := (Fin.castLEEmb hl).trans buffer
  let wF := sub kF (le_max_left _ _)
  have hkg (i : Fin m) : kG i ≤ k :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  let wG (i : Fin m) := sub (kG i) (hkg i)
  obtain ⟨callF, hcallF⟩ := F R bank dst wF hbase
    (fun i j => hdisj i _) (fun j => hdst _)
  choose callG hcallG using fun i : Fin m => G i R arg (bank i) (wG i)
    (fun j => hwork j _) (fun j l => hwork j _) (fun j => hdisj i _)
  let child (i : ℕ) := if hi : i < m then callG ⟨i,hi⟩ else RMCmd.skip
  let clear (i : ℕ) : RMCmd R 0 :=
    if hi : i < m then clearRegister (bank ⟨m-1-i,by omega⟩) else RMCmd.skip
  refine ⟨.seq (regSequence child m) (.seq callF (regSequence clear m)), fun x hx => ?_⟩
  let v (i : Fin m) := g i (List.Vector.ofFn (x ∘ arg))
  let y := registerBank bank x v m
  let out := f (List.Vector.ofFn v)
  let x' := Function.update x dst out
  have hchild : RunsLarge (regSequence child m) x y := by
    rw [← registerBank_empty bank x v]
    refine regSequence_runs child m (registerBank bank x v) ?_
    intro i hi
    let j : Fin m := ⟨i,hi⟩
    rw [show i = j.val from rfl, registerBank_succ bank x v j]
    -- The compiled child reads the caller's original arguments.
    have hargs : List.Vector.ofFn (registerBank bank x v i ∘ arg) =
        List.Vector.ofFn (x ∘ arg) := by
      apply congrArg List.Vector.ofFn
      funext z
      exact registerBank_out bank x v i _ (fun l => (hwork z _).symm)
    have hzero (l : Fin (kG j)) : registerBank bank x v i (wG j l) = 0 :=
      (registerBank_out bank x v i _ (fun k => hdisj k _)).trans (hx _)
    have hrun := hcallG j (registerBank bank x v i) hzero
    rw [hargs] at hrun
    simpa only [child, dite_eq_left j.isLt, v] using hrun
  have hargsF : List.Vector.ofFn (y ∘ bank) = List.Vector.ofFn v := by
    apply congrArg List.Vector.ofFn
    funext i
    exact registerBank_read bank x v i i.isLt
  have hzeroF (i : Fin kF) : y (wF i) = 0 :=
    (registerBank_out bank x v m _ (fun k => hdisj k _)).trans (hx _)
  have hparent := hcallF y hzeroF
  rw [hargsF] at hparent
  have hY : Function.update y dst out = registerBank bank x' v m := by
    funext i
    by_cases hi : i = dst
    · subst i
      rw [Function.update_self, registerBank_out bank x' v m _ hbase]
      simp [x']
    · simp only [Function.update_of_ne hi, y, registerBank]
      split
      · rfl
      · simp [x', hi]
  have hclear : RunsLarge (regSequence clear m) (registerBank bank x' v m) x' := by
    suffices H : RunsLarge (regSequence clear m) (registerBank bank x' v (m-0))
        (registerBank bank x' v (m-m)) by
      simpa only [Nat.sub_zero, Nat.sub_self, registerBank_empty] using H
    refine regSequence_runs clear m (fun i => registerBank bank x' v (m-i)) ?_
    intro i hi
    let j : Fin m := ⟨m-1-i,by omega⟩
    have hidx₁ : m-i = j.val+1 := by dsimp [j]; omega
    have hidx₂ : m-(i+1) = j.val := by dsimp [j]; omega
    have h0 : registerBank bank x' v j.val (bank j) = 0 := by
      unfold registerBank
      rw [dite_eq_right (by
        rintro ⟨l,hl,hlt⟩
        exact (lt_irrefl _ : ¬ j.val < j.val) (by simpa only [bank.injective hl] using hlt))]
      dsimp [x']
      rw [Function.update_of_ne (hbase j)]
      exact hx _
    rw [hidx₁, hidx₂, registerBank_succ]
    have he : Function.update (Function.update (registerBank bank x' v j.val) (bank j) (v j))
        (bank j) 0 = registerBank bank x' v j.val := by
      rw [Function.update_idem, ← h0, Function.update_eq_self]
    refine ⟨0, fun _ _ => ?_⟩
    simpa only [clear,dite_eq_left hi,he] using
      clrR_run (S := 0) (bank j) (Function.update (registerBank bank x' v j.val) (bank j) (v j))
  rw [show Function.update y dst (f (List.Vector.ofFn v)) = registerBank bank x' v m from hY] at hparent
  exact hchild.seq (hparent.seq hclear)

end

end Agafonov.Algthermo.StorageGibbs
