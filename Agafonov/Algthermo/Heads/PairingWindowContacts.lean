module
public import Agafonov.Algthermo.AdaptiveRecurrence
public import Agafonov.Algthermo.SelectorLagBands
@[expose] public section

/-!
# Pair contacts in causal read windows

The proof of the adaptive three-head separation (§§5.4 and 6.3) bounds
the number of later endpoints which can read their earlier partner in
the same leader block or in a trailing head's old part of the block.
The gap tracker may be chosen from the actual realization of the tape.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter
open scoped Classical

/-- A trailer's gap behind the leader is nondecreasing if it moves at most
one cell per step. The gap sampled at nondecreasing block starts has the
same monotonicity. -/
theorem pairingBlockGap_mono (start pos : ℕ → ℕ) (hs : Monotone start)
    (hmove : ∀ n, pos (n+1) ≤ pos n+1) :
    Monotone (fun n => start n - pos (start n)) := by
  apply (monotone_nat_of_le_succ (f := fun n => n-pos n) ?_).comp hs
  intro n
  have H := hmove n
  omega

/-- The earlier endpoint is in the block of the later endpoint, or it
is in a trailing head's width-`w` region strictly before that block. -/
def pairingWindowContact {k : ℕ} (earlier later start : ℕ → ℕ)
    (pos : Fin k → ℕ → ℕ) (w r : ℕ) : Prop :=
  start (later r) ≤ earlier r ∨ ∃ i : Fin k,
    pos i (start (later r)) ≤ earlier r ∧
    earlier r < pos i (start (later r)) + w ∧ earlier r < start (later r)

private theorem pairing_contact_geometry {k : ℕ} (earlier later start : ℕ → ℕ)
    (pos : Fin k → ℕ → ℕ) (w r : ℕ)
    (hstart : start (later r) ≤ later r) (hwidth : later r < start (later r)+w)
    (hpos : ∀ i, pos i (start (later r)) ≤ start (later r))
    (hc : pairingWindowContact earlier later start pos w r) :
    later r-earlier r < 4*w ∨ ∃ i : Fin k,
      later r-earlier r ≤ start (later r)-pos i (start (later r))+w ∧
      start (later r)-pos i (start (later r)) ≤ later r-earlier r+w := by
  rcases hc with h | ⟨i,hlo,hhi,hpre⟩
  · exact Or.inl (by omega)
  · have hp := hpos i
    exact Or.inr ⟨i, by omega, by omega⟩

/-- A block schedule with nondecreasing starts incurs a pathwise
contact bound at every horizon and width covered by the lag estimates.
The first term counts internal pairs and the second counts contacts
with an old read window of one of the `k` trailers. -/
theorem pairingWindowContact_card {k N w : ℕ} (earlier later start : ℕ → ℕ)
    (pos : Fin k → ℕ → ℕ) (K C : ℝ) (hs : Monotone start)
    (hstart : ∀ n, start n ≤ n ∧ n < start n+w)
    (hpos : ∀ i n, pos i n ≤ n)
    (hmove : ∀ i n, pos i (n+1) ≤ pos i n+1)
    (hstrip : ((Finset.range N).filter (fun r => later r < N ∧ later r-earlier r < 4*w)).card
      ≤ K * w * Real.sqrt N * Real.log N)
    (htrack : ∀ g : ℕ → ℕ, Monotone g →
      ((Finset.range N).filter (fun r => later r < N ∧
        later r-earlier r ≤ g (later r)+w ∧ g (later r) ≤ later r-earlier r+w)).card
      ≤ C * Real.sqrt w * (N : ℝ) ^ (3/4 : ℝ) * (Real.log N) ^ (3/2 : ℝ)) :
    ((Finset.range N).filter (fun r => later r < N ∧
      pairingWindowContact earlier later start pos w r)).card ≤
      K * w * Real.sqrt N * Real.log N +
        k * (C * Real.sqrt w * (N : ℝ) ^ (3/4 : ℝ) * (Real.log N) ^ (3/2 : ℝ)) := by
  classical
  let S := (Finset.range N).filter (fun r => later r < N ∧ later r-earlier r < 4*w)
  let g (i : Fin k) (n : ℕ) := start n-pos i (start n)
  let T (i : Fin k) := (Finset.range N).filter (fun r => later r < N ∧
    later r-earlier r ≤ g i (later r)+w ∧ g i (later r) ≤ later r-earlier r+w)
  let E := (Finset.range N).filter (fun r => later r < N ∧
    pairingWindowContact earlier later start pos w r)
  have hg (i : Fin k) : Monotone (g i) := pairingBlockGap_mono start (pos i) hs (hmove i)
  have hT (i : Fin k) : ((T i).card : ℝ) ≤
      C * Real.sqrt w * (N : ℝ) ^ (3/4 : ℝ) * (Real.log N) ^ (3/2 : ℝ) := htrack _ (hg i)
  have hsub : E ⊆ S ∪ Finset.univ.biUnion T := by
    intro r hr
    obtain ⟨hrN,hl,hc⟩ := Finset.mem_filter.mp hr
    have H := pairing_contact_geometry earlier later start pos w r
      (hstart (later r)).1 (hstart (later r)).2 (fun i => hpos i _) hc
    rcases H with h | ⟨i,h₁,h₂⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrN,hl,h⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hrN,hl,h₁,h₂⟩⟩
  have hcard : E.card ≤ S.card + ∑ i : Fin k, (T i).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le) _))
  calc
    (E.card : ℝ) ≤ S.card + ∑ i : Fin k, ((T i).card : ℝ) := by exact_mod_cast hcard
    _ ≤ K * w * Real.sqrt N * Real.log N +
        ∑ _i : Fin k, (C * Real.sqrt w * (N : ℝ) ^ (3/4 : ℝ) * (Real.log N) ^ (3/2 : ℝ)) :=
      add_le_add hstrip (Finset.sum_le_sum (fun i _ => hT i))
    _ = _ := by simp [nsmul_eq_mul]

/-- Linear strip counts with a common additive error also bound the
total contacts. One constant tracker accounts for all internal pairs. -/
theorem pairingWindowContact_card_linear {k N w R : ℕ} (earlier later start : ℕ → ℕ)
    (pos : Fin k → ℕ → ℕ) (hw : 0 < w) (hs : Monotone start) (hlater : Monotone later)
    (hstart : ∀ n, start n ≤ n ∧ n < start n+w)
    (hpos : ∀ i n, pos i n ≤ n) (hmove : ∀ i n, pos i (n+1) ≤ pos i n+1)
    (hR : ∀ r < N, later r < N → later r-earlier r ≤ R)
    (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hlocal : ∀ a L z : ℕ, a+L ≤ N → (((Finset.Ico a (a+L)).filter
      (fun r => later r < N ∧ z ≤ later r-earlier r ∧ later r-earlier r < z+4*w)).card : ℝ) ≤ p*L+e) :
    (((Finset.range N).filter (fun r => later r < N ∧
      pairingWindowContact earlier later start pos w r)).card : ℝ) ≤
      (k+1 : ℝ)*(p*N+((R/(2*w)+1 : ℕ) : ℝ)*e) := by
  let lag (r : ℕ) := later r-earlier r
  let g : Fin (k+1) → ℕ → ℕ := Fin.cons (fun _ => 0)
    (fun i r => start (later r)-pos i (start (later r)))
  have hg (i : Fin (k+1)) : Monotone (g i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact monotone_const
    · exact (pairingBlockGap_mono start (pos j) hs (hmove j)).comp hlater
  have hsub : ((Finset.range N).filter (fun r => later r < N ∧
        pairingWindowContact earlier later start pos w r)) ⊆
      ((Finset.range N).filter (fun r => later r < N ∧
        ∃ i : Fin (k+1), lag r ≤ g i r+w ∧ g i r ≤ lag r+w)) := by
    intro r hr
    obtain ⟨hn,hτ,hcontact⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hn,hτ,?_⟩
    rcases hcontact with h | ⟨i,h₁,h₂,h₃⟩
    · refine ⟨0,?_,?_⟩
      · change later r-earlier r ≤ 0+w
        have H := (hstart (later r)).2
        omega
      · exact Nat.zero_le _
    · refine ⟨i.succ,?_,?_⟩
      · change later r-earlier r ≤ start (later r)-pos i (start (later r))+w
        have H := hstart (later r)
        have H' := hpos i (start (later r))
        omega
      · change start (later r)-pos i (start (later r)) ≤ later r-earlier r+w
        have H := hstart (later r)
        have H' := hpos i (start (later r))
        omega
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by
    simpa only [Nat.cast_add,Nat.cast_one] using selectorLag_anyContacts_le
      (fun r => later r < N) lag g N w R hw hg hR p e hp he hlocal)

end Agafonov.Algthermo.Heads
