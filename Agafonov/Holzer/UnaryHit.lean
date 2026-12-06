module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# First boundary hit of a periodic walk

`k` heads walk on `[0,N]` with period-`p` step sequence `mv`.  The first time some head
reaches a boundary is the lexicographic minimum `(t, r)` over candidate equations.
-/

namespace Agafonov.Holzer.Hit

variable {k : ℕ}

def pos (x : Fin k → ℤ) (mv : ℕ → Fin k → ℤ) (n : ℕ) (i : Fin k) : ℤ :=
  x i + ∑ m ∈ Finset.range n, mv m i

def Dsum (mv : ℕ → Fin k → ℤ) (p : ℕ) (i : Fin k) : ℤ := ∑ m ∈ Finset.range p, mv m i

def Opre (mv : ℕ → Fin k → ℤ) (r : ℕ) (i : Fin k) : ℤ := ∑ m ∈ Finset.range r, mv m i

def Interior (N : ℤ) (x : Fin k → ℤ) : Prop := ∀ i, 0 < x i ∧ x i < N

def Cand (N : ℤ) (x : Fin k → ℤ) (mv : ℕ → Fin k → ℤ) (p : ℕ) (t r : ℕ) (i : Fin k)
    (b : ℤ) : Prop :=
  r < p ∧ (b = 0 ∨ b = N) ∧ (t : ℤ) * Dsum mv p i + Opre mv r i = b - x i

/-- At time `n`, at least one head lies at an endpoint of the interval. -/
def BoundaryContact (N : ℤ) (x : Fin k → ℤ) (mv : ℕ → Fin k → ℤ) (n : ℕ) : Prop :=
  ∃ i, pos x mv n i = 0 ∨ pos x mv n i = N

variable {N : ℤ} {x : Fin k → ℤ} {mv : ℕ → Fin k → ℤ} {p : ℕ}

theorem sum_shift (per : ∀ m, mv (m + p) = mv m) (i : Fin k) (n : ℕ) :
    ∑ m ∈ Finset.range (p + n), mv m i = Dsum mv p i + ∑ m ∈ Finset.range n, mv m i := by
  rw [Finset.sum_range_add]
  unfold Dsum
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [add_comm, congrFun (per m) i]

theorem pos_periodic (per : ∀ m, mv (m + p) = mv m) (t r : ℕ) (i : Fin k) :
    pos x mv (t * p + r) i = x i + t * Dsum mv p i + Opre mv r i := by
  induction t with
  | zero => simp [pos, Opre]
  | succ t ih =>
    have e : (t + 1) * p + r = p + (t * p + r) := by ring
    rw [e]
    unfold pos at ih ⊢
    rw [sum_shift per]
    have ih' : ∑ m ∈ Finset.range (t * p + r), mv m i
        = (t : ℤ) * Dsum mv p i + Opre mv r i := by linarith
    rw [ih']
    push_cast
    ring

theorem pos_succ (n : ℕ) (i : Fin k) : pos x mv (n + 1) i = pos x mv n i + mv n i := by
  unfold pos
  rw [Finset.sum_range_succ]
  ring

theorem cand_iff_hit (hp : 0 < p) (per : ∀ m, mv (m + p) = mv m) (n : ℕ) :
    BoundaryContact N x mv n ↔ ∃ t r i b, n = t * p + r ∧ Cand N x mv p t r i b := by
  constructor
  · rintro ⟨i, h⟩
    have hn : n = (n / p) * p + n % p := by
      rw [mul_comm]; exact (Nat.div_add_mod n p).symm
    have hr : n % p < p := Nat.mod_lt n hp
    have hpos := pos_periodic (x := x) per (n / p) (n % p) i
    rw [← hn] at hpos
    rcases h with h | h
    · exact ⟨n / p, n % p, i, 0, hn, hr, Or.inl rfl, by linarith⟩
    · exact ⟨n / p, n % p, i, N, hn, hr, Or.inr rfl, by linarith⟩
  · rintro ⟨t, r, i, b, hn, hr, hb, hc⟩
    refine ⟨i, ?_⟩
    rw [hn, pos_periodic per]
    rcases hb with hb | hb
    · left; rw [hb] at hc; linarith
    · right; rw [hb] at hc; linarith

theorem interior_of_not_hit (hstep : ∀ m i, |mv m i| ≤ 1) (hint : Interior N x) :
    ∀ m, (∀ m', m' ≤ m → ¬ BoundaryContact N x mv m') →
      ∀ i, 0 < pos x mv m i ∧ pos x mv m i < N := by
  intro m
  induction m with
  | zero =>
    intro _ i
    simpa [pos] using hint i
  | succ m ih =>
    intro h i
    have h1 := ih (fun m' hm' => h m' (by omega)) i
    have h2 := h (m + 1) le_rfl
    have h3 : pos x mv (m + 1) i ≠ 0 ∧ pos x mv (m + 1) i ≠ N :=
      ⟨fun hzero => h2 ⟨i, Or.inl hzero⟩, fun hright => h2 ⟨i, Or.inr hright⟩⟩
    rw [pos_succ] at h3 ⊢
    have h4 := abs_le.mp (hstep m i)
    constructor
    · have : 0 ≤ pos x mv m i + mv m i := by linarith [h4.1]
      exact lt_of_le_of_ne this (Ne.symm h3.1)
    · have : pos x mv m i + mv m i ≤ N := by linarith [h4.2]
      exact lt_of_le_of_ne this h3.2

theorem exists_first_hit (hp : 0 < p) (per : ∀ m, mv (m + p) = mv m)
    (hstep : ∀ m i, |mv m i| ≤ 1) (hint : Interior N x)
    (hc : ∃ t r i b, Cand N x mv p t r i b) :
    ∃ n, BoundaryContact N x mv n ∧ ∀ m < n, ∀ i, 0 < pos x mv m i ∧ pos x mv m i < N := by
  classical
  have hex : ∃ n, BoundaryContact N x mv n := by
    obtain ⟨t, r, i, b, h⟩ := hc
    exact ⟨t * p + r, (cand_iff_hit hp per _).mpr ⟨t, r, i, b, rfl, h⟩⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro m hm
  refine interior_of_not_hit hstep hint m (fun m' hm' => ?_)
  exact Nat.find_min hex (lt_of_le_of_lt hm' hm)

theorem min_cand (hp : 0 < p) (per : ∀ m, mv (m + p) = mv m)
    (hstep : ∀ m i, |mv m i| ≤ 1) (hint : Interior N x)
    {t r : ℕ} {i : Fin k} {b : ℤ} (hc : Cand N x mv p t r i b)
    (hmin : ∀ t' r' i' b', Cand N x mv p t' r' i' b' → t < t' ∨ (t = t' ∧ r ≤ r')) :
    BoundaryContact N x mv (t * p + r) ∧
      ∀ m < t * p + r, ∀ i, 0 < pos x mv m i ∧ pos x mv m i < N := by
  have h0 : BoundaryContact N x mv (t * p + r) := (cand_iff_hit hp per _).mpr ⟨t, r, i, b, rfl, hc⟩
  obtain ⟨n1, hn1, hn1min⟩ := exists_first_hit hp per hstep hint ⟨t, r, i, b, hc⟩
  have hle : n1 ≤ t * p + r := by
    by_contra hlt
    obtain ⟨j, hj⟩ := h0
    have := hn1min _ (lt_of_not_ge hlt) j
    rcases hj with hj | hj <;> omega
  obtain ⟨t1, r1, i1, b1, hn, hc1⟩ := (cand_iff_hit hp per n1).mp hn1
  have hr1 := hc1.1
  have hr := hc.1
  have hge : t * p + r ≤ n1 := by
    rcases hmin t1 r1 i1 b1 hc1 with h | ⟨h1, h2⟩
    · rw [hn]
      have : (t + 1) * p ≤ t1 * p := Nat.mul_le_mul_right p h
      nlinarith
    · rw [hn, ← h1]; omega
  have heq : n1 = t * p + r := le_antisymm hle hge
  rw [← heq]
  exact ⟨hn1, hn1min⟩

theorem no_cand_interior (hp : 0 < p) (per : ∀ m, mv (m + p) = mv m)
    (hstep : ∀ m i, |mv m i| ≤ 1) (hint : Interior N x)
    (hno : ∀ t r i b, ¬ Cand N x mv p t r i b) :
    ∀ n i, 0 < pos x mv n i ∧ pos x mv n i < N := by
  intro n
  refine interior_of_not_hit hstep hint n (fun m' _ hh => ?_)
  obtain ⟨t, r, i, b, _, hc⟩ := (cand_iff_hit hp per m').mp hh
  exact hno t r i b hc

theorem pos_range_succ (hstep : ∀ m i, |mv m i| ≤ 1) {n : ℕ}
    (hn : ∀ i, 0 < pos x mv n i ∧ pos x mv n i < N) (i : Fin k) :
    0 ≤ pos x mv (n + 1) i ∧ pos x mv (n + 1) i ≤ N := by
  rw [pos_succ]
  have h4 := abs_le.mp (hstep n i)
  have := hn i
  constructor <;> linarith [h4.1, h4.2]

end Agafonov.Holzer.Hit
