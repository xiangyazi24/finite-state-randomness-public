import Agafonov.Algthermo.PushdownSelection
import Agafonov.Algthermo.CounterBlockTrace
import Mathlib.Data.List.OfFn

/-!
# Selection ranks and snapshot clocks

The first occurrence of a read rank is the early snapshot.
A stable configuration at that rank is the late snapshot.
-/

namespace Agafonov.Algthermo.Storage

open Filter
open scoped Classical
noncomputable section

namespace Control

variable {C : Type}

/-- A defined step is either a silent transition or a read transition. -/
theorem selectionStep_cases (M : Control C) (w : Word)
    {t r s : ℕ} {c e : C}
    (hc : M.trace w t = some (c,r))
    (he : M.trace w (t+1) = some (e,s)) :
    (M.silent c = true ∧ M.advance c none = some e ∧ s = r) ∨
    (∃ b : Bit, M.silent c = false ∧ w[r]? = some b ∧
      M.advance c (some b) = some e ∧ s = r+1) := by
  cases hs : M.silent c with
  | true =>
      cases ha : M.advance c none with
      | none => simp [Control.trace,hc,hs,ha] at he
      | some d =>
          have H : (d,r) = (e,s) := by
            simpa [Control.trace,hc,hs,ha] using he
          obtain ⟨hd,hr⟩ := Prod.mk.inj H
          subst e
          subst s
          exact Or.inl ⟨rfl,rfl,rfl⟩
  | false =>
      cases hb : w[r]? with
      | none => simp [Control.trace,hc,hs,hb] at he
      | some b =>
          cases ha : M.advance c (some b) with
          | none => simp [Control.trace,hc,hs,hb,ha] at he
          | some d =>
              have H : (d,r+1) = (e,s) := by
                simpa [Control.trace,hc,hs,hb,ha] using he
              obtain ⟨hd,hr⟩ := Prod.mk.inj H
              subst e
              subst s
              exact Or.inr ⟨b,rfl,rfl,ha,rfl⟩

/-- A defined trace consumes only available letters. -/
theorem selectionTrace_rank_le_length (M : Control C) (w : Word) :
    ∀ t c r, M.trace w t = some (c,r) → r ≤ w.length := by
  intro t
  induction t with
  | zero =>
      intro c r hc
      have H : (M.initial,0) = (c,r) := Option.some.inj hc
      have hr : 0 = r := congrArg Prod.snd H
      omega
  | succ t ih =>
      intro c r hc
      obtain ⟨a,s,ha⟩ := M.trace_exists_before w (Nat.le_succ t) hc
      rcases M.selectionStep_cases w ha hc with ⟨_,_,hr⟩ | ⟨b,_,hb,_,hr⟩
      · rw [hr]
        exact ih a s ha
      · obtain ⟨hs,_⟩ := List.getElem?_eq_some_iff.mp hb
        omega

/-- Ranks are nondecreasing along any defined bounded execution. -/
theorem selectionTrace_rank_mono (M : Control C) {B : ℕ} (hB : M.Bounded B)
    (w : Word) {t u r s : ℕ} {c e : C} (htu : t ≤ u)
    (hc : M.trace w t = some (c,r)) (he : M.trace w u = some (e,s)) :
    r ≤ s := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le htu
  rw [hk] at he
  exact (M.bounded_trace_interval B hB w t k r s c e hc he).1

/-- No earlier step has the indicated read rank. -/
def firstReadRank (M : Control C) (w : Word) (r t : ℕ) : Prop :=
  ∀ u < t, ¬ M.atSnapshot .early w r u

/-- A successful read reaches its next rank for the first time. -/
theorem firstReadRank_after_read (M : Control C) {B : ℕ} (hB : M.Bounded B)
    (w : Word) {t r : ℕ} {c : C}
    (hc : M.trace w t = some (c,r)) :
    M.firstReadRank w (r+1) (t+1) := by
  intro u hu
  rintro ⟨e,he,_⟩
  have H := M.selectionTrace_rank_mono hB w (show u≤t by omega) he hc
  omega

/-- A silent step does not begin a read rank. -/
theorem not_firstReadRank_after_silent (M : Control C) (w : Word)
    {t r : ℕ} {c : C} (hc : M.trace w t = some (c,r)) :
    ¬ M.firstReadRank w r (t+1) := by
  intro h
  exact h t (Nat.lt_succ_self t) ⟨c,hc,by intro H; cases H⟩

/-- A candidate with no earlier candidate is the snapshot. -/
theorem selectionSnapshot_of_minimal (M : Control C) (τ : Timing)
    (w : Word) {r t : ℕ} {c : C}
    (hc : M.trace w t = some (c,r))
    (hs : τ = .late → M.silent c = false)
    (hmin : ∀ u < t, ¬ M.atSnapshot τ w r u) :
    M.snapshot τ w r = some c := by
  let h : ∃ u, M.atSnapshot τ w r u := ⟨t,c,hc,hs⟩
  have hlo : t ≤ Nat.find h := by
    apply le_of_not_gt
    intro H
    exact hmin _ H (Nat.find_spec h)
  have hhi : Nat.find h ≤ t := Nat.find_min' h ⟨c,hc,hs⟩
  have ht : M.time τ w r = some t := by
    unfold Control.time
    rw [dif_pos h,le_antisymm hhi hlo]
  simp [Control.snapshot,ht,hc]

/-- Stable configurations at a defined rank cannot be preceded by
another stable configuration at that same rank. -/
theorem selectionLate_minimal (M : Control C) {B : ℕ} (hB : M.Bounded B)
    (w : Word) {t r : ℕ} {c : C}
    (hc : M.trace w t = some (c,r)) :
    ∀ u < t, ¬ M.atSnapshot .late w r u := by
  intro u hu
  rintro ⟨e,he,hs⟩
  obtain ⟨f,s,hf⟩ := M.trace_exists_before w (show u+1≤t by omega) hc
  rcases M.selectionStep_cases w he hf with ⟨htrue,_,_⟩ | ⟨_,_,_,_,hr⟩
  · rw [hs rfl] at htrue
    cases htrue
  · have H := M.selectionTrace_rank_mono hB w (show u+1≤t by omega) hf hc
    omega

/-- In either convention a snapshot determined in a longer word
has the same decision on the word ending at that rank. -/
theorem selectionDecision_of_snapshot {m : ℕ} (P : CounterSelector m)
    (x : Tape) {n r : ℕ} (hr : r≤n)
    (c : Fin P.states × (Fin m → ℕ))
    (hc : P.toCounterMachine.control.snapshot P.timing (prefixList x n) r = some c) :
    P.decision (prefixList x r) = P.keep c.1 (signs c.2) := by
  unfold CounterSelector.decision
  rw [prefix_length,Control.snapshot_window_eq P.toCounterMachine.control P.timing x r n r
    le_rfl hr,hc]
  rfl

end Control

private theorem selectionTake_tape (x : Tape) (n r : ℕ) (hr : r≤n) :
    (prefixList x n).take r = prefixList x r := by
  have H := prefix_add x r (n-r)
  rw [Nat.add_sub_of_le hr] at H
  calc
    (prefixList x n).take r = (prefixList x r).take r := by
      rw [H,List.take_append_of_le_length (by rw [prefix_length])]
    _ = prefixList x r := List.take_of_length_le (by rw [prefix_length])

/-- The list of decisions on the actual tape can be indexed by
physical read ranks rather than by a dependent word length. -/
theorem selectedWord_tape_formula (keep : Word → Bool) (x : Tape) (n : ℕ) :
    selectedWord keep (prefixList x n) =
      (List.ofFn fun i : Fin n =>
        if keep (prefixList x i.val) then some (x i.val) else none).filterMap id := by
  unfold selectedWord
  apply congrArg (fun l : List (Option Bit) => l.filterMap id)
  rw [List.ofFn_congr (prefix_length x n)]
  apply congrArg List.ofFn
  funext i
  change (if keep ((prefixList x n).take i.val) then
    some ((prefixList x n).get (Fin.cast (prefix_length x n).symm i)) else none) =
      (if keep (prefixList x i.val) then some (x i.val) else none)
  rw [selectionTake_tape x n i.val i.isLt.le]
  have H : (prefixList x n).get (Fin.cast (prefix_length x n).symm i) = x i.val := by
    simp [prefixList]
  rw [H]

/-- Each next read appends exactly one letter or none. -/
theorem selectedWord_tape_succ (keep : Word → Bool) (x : Tape) (n : ℕ) :
    selectedWord keep (prefixList x (n+1)) =
      selectedWord keep (prefixList x n) ++
        (if keep (prefixList x n) then [x n] else []) := by
  rw [selectedWord_tape_formula keep x (n+1),selectedWord_tape_formula keep x n,
    List.ofFn_succ',List.concat_eq_append,List.filterMap_append]
  cases h : keep (prefixList x n) <;> simp [h]

/-- The empty input has no selected letters. -/
theorem selectedWord_tape_zero (keep : Word → Bool) (x : Tape) :
    selectedWord keep (prefixList x 0) = [] := by
  rw [selectedWord_tape_formula]
  simp

/-- At most one selected symbol is added at each physical step. -/
theorem selectedWord_tape_length_le (keep : Word → Bool) (x : Tape) (n : ℕ) :
    (selectedWord keep (prefixList x n)).length≤n := by
  induction n with
  | zero => exact (congrArg List.length (selectedWord_tape_zero keep x)).le
  | succ n ih =>
      rw [selectedWord_tape_succ]
      cases h : keep (prefixList x n)
      · simpa [h] using ih.trans (Nat.le_succ n)
      · simpa [h] using Nat.succ_le_succ ih

/-- Positive lower density supplies every finite output length,
without a convergence assumption on the density. -/
theorem selectedWord_tape_length_surjective (keep : Word → Bool) (x : Tape)
    (hd : 0<selectionDensity keep x) :
    ∀ j : ℕ, ∃ n, (selectedWord keep (prefixList x n)).length=j := by
  let a (n : ℕ) := (selectedWord keep (prefixList x n)).length
  let f (n : ℕ) : ℝ := (a n : ℝ)/(n : ℝ)
  let δ := selectionDensity keep x/2
  have hδ : 0<δ := half_pos hd
  have hδd : δ<liminf f atTop := half_lt_self hd
  have hlower : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of ⟨0,fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hδd hlower)
  have hunbounded (j : ℕ) : ∃ n, j<a n := by
    obtain ⟨k,hk⟩ := exists_nat_gt ((j : ℝ)/δ)
    let n := max (max N 1) k
    have hn : (0 : ℝ)<n := Nat.cast_pos.mpr
      (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans (le_max_left _ _)))
    have H := (lt_div_iff₀ hn).mp (hN n ((le_max_left N 1).trans (le_max_left _ _)))
    have hj : (j : ℝ)<(a n : ℝ) := by
      calc
        _ < (k : ℝ)*δ := (div_lt_iff₀ hδ).mp hk
        _ ≤ (n : ℝ)*δ := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (le_max_right _ _)) hδ.le
        _ = δ*(n : ℝ) := mul_comm _ _
        _ < _ := H
    exact ⟨n,by exact_mod_cast hj⟩
  intro j
  change ∃ n, a n = j
  have h : ∃ n, j≤a n := by
    obtain ⟨n,hn⟩ := hunbounded j
    exact ⟨n,hn.le⟩
  let n := Nat.find h
  have hn : j≤a n := Nat.find_spec h
  refine ⟨n,le_antisymm ?_ hn⟩
  by_cases hnz : n=0
  · rw [hnz]
    change (selectedWord keep (prefixList x 0)).length ≤ j
    rw [selectedWord_tape_zero keep x]
    exact Nat.zero_le j
  · obtain ⟨k,hkn⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    have hk : a k<j := by
      apply lt_of_not_ge
      intro H
      have H' := Nat.find_min' h H
      change n≤k at H'
      omega
    have hs : a (k+1)≤a k+1 := by
      change (selectedWord keep (prefixList x (k+1))).length ≤
        (selectedWord keep (prefixList x k)).length + 1
      rw [selectedWord_tape_succ]
      cases keep (prefixList x k) <;> simp
    rw [hkn]
    change a (k+1) ≤ j
    exact hs.trans (Nat.succ_le_of_lt hk)

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.Control.selectionStep_cases
#print axioms Agafonov.Algthermo.Storage.Control.selectionTrace_rank_le_length
#print axioms Agafonov.Algthermo.Storage.Control.selectionTrace_rank_mono
#print axioms Agafonov.Algthermo.Storage.Control.firstReadRank_after_read
#print axioms Agafonov.Algthermo.Storage.Control.not_firstReadRank_after_silent
#print axioms Agafonov.Algthermo.Storage.Control.selectionSnapshot_of_minimal
#print axioms Agafonov.Algthermo.Storage.Control.selectionLate_minimal
#print axioms Agafonov.Algthermo.Storage.Control.selectionDecision_of_snapshot
#print axioms Agafonov.Algthermo.Storage.selectedWord_tape_formula
#print axioms Agafonov.Algthermo.Storage.selectedWord_tape_succ
#print axioms Agafonov.Algthermo.Storage.selectedWord_tape_zero
#print axioms Agafonov.Algthermo.Storage.selectedWord_tape_length_le
#print axioms Agafonov.Algthermo.Storage.selectedWord_tape_length_surjective
