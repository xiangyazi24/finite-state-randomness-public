module
public import Agafonov.Holzer.UnaryAlgJump
@[expose] public section

/-!
# Orbit, period and drifts by an accumulating loop (Theorem 17, upper bound)

`perA`, `dpA`, `dnA` are the contents after `r` iterations of the register loop that follows the
all-letter orbit from `s0` for `q` steps: the period (set when the orbit first returns to `s0`),
and the positive and negative displacements of every head, accumulated until the period is
found.  After `q` iterations they give `jper` and (the difference of) `hdr`.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Sim

variable {k : ℕ}

/-- The period found after `r` iterations. -/
def perA (t : Tab k) (s0 : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => if perA t s0 r = 0 ∧ orb t s0 (r + 1) = s0 then r + 1 else perA t s0 r

/-- The positive displacement of head `h` accumulated after `r` iterations. -/
def dpA (t : Tab k) (s0 : ℕ) (h : Fin k) : ℕ → ℕ
  | 0 => 0
  | r + 1 => dpA t s0 h r + (if perA t s0 r = 0 then (((stp t (orb t s0 r)).2 h).val) / 2 else 0)

/-- The negative displacement of head `h` accumulated after `r` iterations. -/
def dnA (t : Tab k) (s0 : ℕ) (h : Fin k) : ℕ → ℕ
  | 0 => 0
  | r + 1 => dnA t s0 h r + (if perA t s0 r = 0 then 1 - (((stp t (orb t s0 r)).2 h).val) else 0)

theorem perA_spec (t : Tab k) (s0 : ℕ) (r : ℕ) :
    (perA t s0 r = 0 ∨ (0 < perA t s0 r ∧ perA t s0 r ≤ r ∧ orb t s0 (perA t s0 r) = s0)) ∧
    (perA t s0 r = 0 → ∀ p, 0 < p → p ≤ r → orb t s0 p ≠ s0) ∧
    (0 < perA t s0 r → ∀ p, 0 < p → p < perA t s0 r → orb t s0 p ≠ s0) := by
  induction r with
  | zero => exact ⟨Or.inl rfl, fun p hp hpr => by omega, fun h => by simp [perA] at h⟩
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    by_cases hc : perA t s0 r = 0 ∧ orb t s0 (r + 1) = s0
    · have e : perA t s0 (r + 1) = r + 1 := by simp [perA, hc.1, hc.2]
      rw [e]
      refine ⟨Or.inr ⟨by omega, le_rfl, hc.2⟩, fun h => by omega, fun _ p hp hpr => ?_⟩
      exact h2 hc.1 p hp (by omega)
    · have e : perA t s0 (r + 1) = perA t s0 r := by simp only [perA]; rw [ite_eq_right hc]
      rw [e]
      refine ⟨?_, fun h0 p hp hpr => ?_, fun hpos p hp hpr => h3 hpos p hp hpr⟩
      · rcases h1 with h | ⟨a, b, c⟩
        · left; exact h
        · right; exact ⟨a, by omega, c⟩
      · by_cases hpr' : p ≤ r
        · exact h2 h0 p hp hpr'
        · have : p = r + 1 := by omega
          subst this
          intro hh
          exact hc ⟨h0, hh⟩

theorem perA_eq_jper {t : Tab k} {s0 : ℕ} {q : ℕ}
    {p0 : ℕ} (hp0 : 0 < p0) (hpq : p0 ≤ q) (hps : orb t s0 p0 = s0) :
    perA t s0 q = jper t s0 := by
  have hex : ∃ p, 0 < p ∧ orb t s0 p = s0 := ⟨p0, hp0, hps⟩
  have hj : jper t s0 = Nat.find hex := by
    unfold jper
    rw [dite_eq_left hex]
  obtain ⟨hs1, hs2, hs3⟩ := perA_spec t s0 q
  have hpos : 0 < perA t s0 q := by
    by_contra hz
    exact hs2 (by omega) p0 hp0 hpq hps
  obtain ⟨-, -, hor⟩ : 0 < perA t s0 q ∧ perA t s0 q ≤ q ∧ orb t s0 (perA t s0 q) = s0 := by
    rcases hs1 with h | h
    · omega
    · exact h
  have hle : jper t s0 ≤ perA t s0 q := by
    rw [hj]; exact Nat.find_min' hex ⟨hpos, hor⟩
  have hspec := Nat.find_spec hex
  rw [← hj] at hspec
  by_contra hne
  have hlt : jper t s0 < perA t s0 q := by omega
  exact hs3 hpos _ hspec.1 hlt hspec.2

theorem perA_zero_iff {t : Tab k} {s0 : ℕ} (hjp : 0 < jper t s0)
    (hjs : orb t s0 (jper t s0) = s0) (r : ℕ) :
    perA t s0 r = 0 ↔ r < jper t s0 := by
  have hex : ∃ p, 0 < p ∧ orb t s0 p = s0 := ⟨_, hjp, hjs⟩
  have hj : jper t s0 = Nat.find hex := by
    unfold jper
    rw [dite_eq_left hex]
  obtain ⟨hs1, hs2, hs3⟩ := perA_spec t s0 r
  constructor
  · intro h0
    by_contra hge
    exact hs2 h0 _ hjp (by omega) hjs
  · intro hlt
    rcases hs1 with h | ⟨a, b, c⟩
    · exact h
    · exfalso
      have := Nat.find_min hex (m := perA t s0 r) (by omega)
      exact this ⟨a, c⟩

theorem dpA_sub_dnA (t : Tab k) (s0 : ℕ) (h : Fin k) (r : ℕ) :
    (dpA t s0 h r : ℤ) - dnA t s0 h r =
      ∑ i ∈ Finset.range r, if perA t s0 i = 0 then
        ((((stp t (orb t s0 i)).2 h).val : ℤ) - 1) else 0 := by
  induction r with
  | zero => simp [dpA, dnA]
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [dpA, dnA]
    split_ifs
    · have := ((stp t (orb t s0 r)).2 h).isLt
      push_cast
      omega
    · simp

theorem drift_final {t : Tab k} {s0 : ℕ} (hjq : jper t s0 ≤ t.q) (hjp : 0 < jper t s0)
    (hjs : orb t s0 (jper t s0) = s0) (h : Fin k) :
    (dpA t s0 h t.q : ℤ) - dnA t s0 h t.q = hdr t s0 h := by
  rw [dpA_sub_dnA]
  unfold hdr
  have : ∀ i ∈ Finset.range t.q, (if perA t s0 i = 0 then
        ((((stp t (orb t s0 i)).2 h).val : ℤ) - 1) else 0) =
      if i < jper t s0 then ((((stp t (orb t s0 i)).2 h).val : ℤ) - 1) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hij : i < jper t s0
    · rw [ite_eq_left hij, ite_eq_left ((perA_zero_iff hjp hjs i).mpr hij)]
    · rw [ite_eq_right hij, ite_eq_right (fun h0 => hij ((perA_zero_iff hjp hjs i).mp h0))]
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem dpA_le (t : Tab k) (s0 : ℕ) (h : Fin k) (r : ℕ) : dpA t s0 h r ≤ r := by
  induction r with
  | zero => simp [dpA]
  | succ r ih =>
    simp only [dpA]
    have := ((stp t (orb t s0 r)).2 h).isLt
    split_ifs <;> omega

theorem dnA_le (t : Tab k) (s0 : ℕ) (h : Fin k) (r : ℕ) : dnA t s0 h r ≤ r := by
  induction r with
  | zero => simp [dnA]
  | succ r ih =>
    simp only [dnA]
    split_ifs <;> omega

theorem perA_le (t : Tab k) (s0 : ℕ) (r : ℕ) : perA t s0 r ≤ r := by
  have := (perA_spec t s0 r).1
  omega

end Agafonov.Holzer.Alg
