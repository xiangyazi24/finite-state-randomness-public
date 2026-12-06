module
public import Agafonov.Algthermo.Heads.FlagWaitingTime
public import Agafonov.Algthermo.QuotaTiming
@[expose] public section

/-!
# Truncated backward flag lags

The occupancy argument of *Selection-based multi-head Kamae–Weiss*
(§3.7.2) evaluates a deterministic finite flag window at each grid
point. The `κ`-th set flag counted backwards determines the lag.
The finite window makes the band events independent on disjoint
residue classes.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

/-- The preceding flags listed from most recent to oldest. -/
def reversedFlags (f : ℕ → Fin 2) (M : ℕ) (t : ℕ) : Fin 2 := f (M-1-t)

/-- The lag event in one deterministic flag window. Address (t)
in the reversed list gives physical lag `2*(t+1)`. -/
def backwardFlagBand (f : ℕ → Fin 2) (M κ H z w : ℕ) : Prop :=
  ∃ t < H, z ≤ 2*(t+1) ∧ 2*(t+1) < z+w ∧
    reversedFlags f M t = 1 ∧ retained (fun j => reversedFlags f M j = 1) t = κ-1

private theorem count_flagFin_eq_retained (f : ℕ → Fin 2) (n : ℕ) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => f i.val = 1)).card =
      retained (fun i => f i = 1) n := by
  unfold retained
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_univ,true_and] at hi ⊢
    exact ⟨i.isLt,hi⟩
  · intro i _ j _ he
    exact Fin.ext he
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    refine ⟨⟨i,hi.1⟩,?_,rfl⟩
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hi.2

private theorem reversed_retained_congr {f g : ℕ → Fin 2} (M n : ℕ)
    (h : ∀ t < n, reversedFlags f M t = reversedFlags g M t) :
    retained (fun i => reversedFlags f M i = 1) n =
      retained (fun i => reversedFlags g M i = 1) n := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    rw [retained_succ,retained_succ,ih (fun t ht => h t (by omega)),h n (by omega)]

/-- The truncated lag-band test needs only the roots in its preceding
window, so evaluating it does not depend on any later flags. -/
theorem backwardFlagBand_window_congr (f g : ℕ → Fin 2) (M κ H z w : ℕ) (hHM : H ≤ M)
    (h : ∀ t, M-H ≤ t → t < M → f t = g t) :
    backwardFlagBand f M κ H z w ↔ backwardFlagBand g M κ H z w := by
  have he (t : ℕ) (ht : t < H) : reversedFlags f M t = reversedFlags g M t :=
    h _ (by omega) (by omega)
  unfold backwardFlagBand
  apply exists_congr
  intro t
  apply and_congr_right
  intro ht
  rw [he t ht, reversed_retained_congr M t (fun j hj => he j (hj.trans ht))]

/-- The probability of a truncated physical lag lying in an integer
band of width `w` is at most `w / √κ`. -/
theorem backwardFlagBand_mass_le {I : Type*} [DecidableEq I]
    (a : ℕ → I) (ha : Function.Injective a) (M κ H z w : ℕ) (hHM : H ≤ M) (hκ : 0 < κ) :
    fairRootLaw I {x | backwardFlagBand (fun i => x (a i)) M κ H z w} ≤
      ENNReal.ofReal ((w : ℝ) / Real.sqrt (κ : ℝ)) := by
  let S := (Finset.range H).filter (fun t => z ≤ 2*(t+1) ∧ 2*(t+1) < z+w)
  let E (t : ℕ) : Set (I → Fin 2) := {x |
    reversedFlags (fun i => x (a i)) M t = 1 ∧
      retained (fun j => reversedFlags (fun i => x (a i)) M j = 1) t = κ-1}
  have hE (t : ℕ) (ht : t ∈ S) :
      fairRootLaw I (E t) ≤ ENNReal.ofReal (1/Real.sqrt (κ : ℝ)) := by
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    let u (i : Fin (t+1)) := a (M-1-i.val)
    have hu : Function.Injective u := by
      intro i j he
      have h' : M-1-i.val = M-1-j.val := ha he
      exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    have hlabel : E t = {x | x (u (Fin.last t)) = 1 ∧
        (Finset.univ.filter (fun i : Fin t => x (u i.castSucc) = 1)).card = κ-1} := by
      ext x
      simp only [E,Set.mem_ofPred_eq,reversedFlags]
      rw [show (Finset.univ.filter (fun i : Fin t => x (u i.castSucc) = 1)).card =
          retained (fun j => x (a (M-1-j)) = 1) t from
        count_flagFin_eq_retained (fun j => x (a (M-1-j))) t]
      rfl
    rw [hlabel]
    exact fairFlags_wait_atom_le t κ hκ u hu
  have hcount : S.card ≤ w := by
    let f (t : S) : Fin w := ⟨2*(t.val+1)-z,by
      have h := (Finset.mem_filter.mp t.property).2
      omega⟩
    have hf : Function.Injective f := by
      intro u v h
      apply Subtype.ext
      have hu := (Finset.mem_filter.mp u.property).2.1
      have hv := (Finset.mem_filter.mp v.property).2.1
      have h' : 2*(u.val+1)-z = 2*(v.val+1)-z := congrArg Fin.val h
      omega
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hunion : {x | backwardFlagBand (fun i => x (a i)) M κ H z w} = ⋃ t ∈ S, E t := by
    ext x
    simp only [backwardFlagBand,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨t,ht,hz,hw,h₁,h₂⟩
      exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht,hz,hw⟩,h₁,h₂⟩
    · rintro ⟨t,ht,h₁,h₂⟩
      exact ⟨t,Finset.mem_range.mp (Finset.mem_filter.mp ht).1,
        (Finset.mem_filter.mp ht).2.1,(Finset.mem_filter.mp ht).2.2,h₁,h₂⟩
  rw [hunion]
  calc
    _ ≤ ∑ t ∈ S, fairRootLaw I (E t) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _t ∈ S, ENNReal.ofReal (1/Real.sqrt (κ : ℝ)) := Finset.sum_le_sum hE
    _ = (S.card : ℝ≥0∞) * ENNReal.ofReal (1/Real.sqrt (κ : ℝ)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (w : ℝ≥0∞) * ENNReal.ofReal (1/Real.sqrt (κ : ℝ)) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),mul_one_div]

end
end Agafonov.Algthermo.Heads
