module
public import Agafonov.Algthermo.BlindFeedback
@[expose] public section

/-!
# Read footprints of blind feedback windows

In the restricted blind separator (§2.4), a block of source
centers whose diameter is at most half the safety margin is
invisible to the full pre-read record of each permitted head.
The bound uses the actual read times of that record.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

private theorem feedbackPosition_span {k : ℕ} (F : FeedbackTable k) (x : ℕ → Fin 2)
    (n d : ℕ) :
    (feedbackRun F x n).1 ≤ (feedbackRun F x (n+d)).1 ∧
      (feedbackRun F x (n+d)).1 ≤ (feedbackRun F x n).1+d := by
  induction d with
  | zero => simp
  | succ d ih =>
    let s := feedbackRun F x (n+d)
    let mv := F (priorRecords k s.2) (x s.1) (x (n+d))
    rw [show n+(d+1) = n+d+1 by omega,feedbackRun]
    change (feedbackRun F x n).1 ≤ s.1+mv.toNat ∧
      s.1+mv.toNat ≤ (feedbackRun F x n).1+(d+1)
    have h := Bool.toNat_le mv
    change (feedbackRun F x n).1 ≤ s.1 ∧ s.1 ≤ (feedbackRun F x n).1+d at ih
    omega

/-- A stored feedback record is the record of the trailer address
and leader letter at its original read time. -/
theorem feedbackRecord_at {k : ℕ} (F : FeedbackTable k) (x : ℕ → Fin 2) (n t : ℕ)
    (ht : t < n) :
    (feedbackRun F x n).2[t]? =
      some ⟨x (feedbackRun F x t).1,x t,
        F (priorRecords k (feedbackRun F x t).2) (x (feedbackRun F x t).1) (x t)⟩ := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hlen := (feedbackPosition k F x n).2
    rw [feedbackRun]
    by_cases h : t < n
    · simp only [List.getElem?_append_left (by rwa [hlen])]
      exact ih h
    · have he : t = n := by omega
      subst t
      simp [hlen]

/-- A bounded pre-read feedback window uses exactly the preceding
un-padded time indices once the record length is reached. -/
theorem priorRecords_at {k : ℕ} (F : FeedbackTable k) (x : ℕ → Fin 2) (l n : ℕ)
    (hl : l ≤ n) (i : Fin l) :
    let t := n+i.val-l
    (priorRecords l (feedbackRun F x n).2) i =
      some ⟨x (feedbackRun F x t).1,x t,
        F (priorRecords k (feedbackRun F x t).2) (x (feedbackRun F x t).1) (x t)⟩ := by
  intro t
  have ht : t < n := by dsimp [t]; have := i.isLt; omega
  unfold priorRecords
  rw [(feedbackPosition k F x n).2,ite_eq_left (by omega)]
  exact feedbackRecord_at F x n t ht

/-- A short source block is absent from all the trailer reads in
a permitted feedback window. This uses only monotone unit-speed
movement and the two margins at the target time. -/
theorem blindSourceBlock_outside_records {k : ℕ} (F : FeedbackTable k) (x : ℕ → Fin 2)
    (l n a b c R : ℕ) (hl : l < R) (hlt : l ≤ n)
    (hc : a ≤ c ∧ c ≤ b) (hwidth : b-a ≤ R)
    (hmargin : (feedbackRun F x n).1+2*R ≤ c ∨ c+2*R ≤ (feedbackRun F x n).1) :
    ∀ i : Fin l, let p := (feedbackRun F x (n+i.val-l)).1
      p < a ∨ b < p := by
  intro i p
  let t := n+i.val-l
  have ht : t ≤ n := by dsimp [t]; have := i.isLt; omega
  have hd : n-t ≤ l := by dsimp [t]; omega
  have hspan := feedbackPosition_span F x t (n-t)
  rw [Nat.add_sub_of_le ht] at hspan
  change p ≤ (feedbackRun F x n).1 ∧ (feedbackRun F x n).1 ≤ p+(n-t) at hspan
  omega

end Agafonov.Algthermo.Heads
