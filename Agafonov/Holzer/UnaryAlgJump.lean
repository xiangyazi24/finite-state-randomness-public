module
public import Agafonov.Holzer.UnaryAlgRun
@[expose] public section

/-!
# The safe jump (Theorem 17, upper bound)

If a configuration is far from both markers and the machine has been in the all-letter regime
for `q` steps, then the state sequence is periodic with period `jper t s`, each head drifts by
`hdr t s h` per period, and any number `T` of periods that keeps every head `q + 1` away from the
markers can be skipped in one go.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Sim

variable {k : ℕ}

open Classical in
/-- The least positive period of the state orbit from `s` (zero if there is none). -/
noncomputable def jper (t : Tab k) (s : ℕ) : ℕ :=
  if h : ∃ p, 0 < p ∧ orb t s p = s then Nat.find h else 0

/-- Net displacement of head `h` over one period of the orbit from `s`. -/
noncomputable def hdr (t : Tab k) (s : ℕ) (h : Fin k) : ℤ :=
  ∑ r ∈ Finset.range (jper t s), ((((stp t (orb t s r)).2 h).val : ℤ) - 1)

/-- The state `s` was reached by `q` all-letter steps from a state `u`. -/
def Lookback (t : Tab k) (s : ℕ) : Prop :=
  ∃ u, u < t.q ∧ orb t u t.q = s ∧ ∀ n < t.q, (fS t (orb t u n)).isSome

theorem opre_abs {mv : ℕ → Fin k → ℤ} (h : ∀ m i, |mv m i| ≤ 1) (r : ℕ) (i : Fin k) :
    |Hit.Opre mv r i| ≤ r := by
  induction r with
  | zero => simp [Hit.Opre]
  | succ r ih =>
    have e : Hit.Opre mv (r + 1) i = Hit.Opre mv r i + mv r i := by
      simp [Hit.Opre, Finset.sum_range_succ]
    rw [e]
    have h1 := h r i
    have h2 := abs_add_le (Hit.Opre mv r i) (mv r i)
    push_cast
    linarith

/-- A period and the all-letter run realising the orbit. -/
theorem exists_period {t : Tab k} (hv : t.Valid) {s : ℕ} (hl : Lookback t s) :
    ∃ F : FRun t s, 0 < jper t s ∧ jper t s ≤ t.q ∧ F.σ (jper t s) = s := by
  obtain ⟨u, hu, rfl, hdef⟩ := hl
  obtain ⟨F, p, hp0, hpq, hps⟩ := exists_frun hv hu hdef
  have hex : ∃ p, 0 < p ∧ orb t (orb t u t.q) p = orb t u t.q :=
    ⟨p, hp0, by rw [← (frun_orb F p).1]; exact hps⟩
  have hj : jper t (orb t u t.q) = Nat.find hex := by
    unfold jper
    rw [dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have hmin : Nat.find hex ≤ p := Nat.find_min' hex ⟨hp0, by rw [← (frun_orb F p).1]; exact hps⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [hj]; exact hspec.1
  · rw [hj]; omega
  · rw [hj, (frun_orb F _).1]; exact hspec.2

theorem walk_bound (x d o T' T Q q N : ℤ) (hQ : Q = q + 1) (hxQ : Q ≤ x) (hxN : x + Q ≤ N)
    (hT1 : Q ≤ x + T * d) (hT2 : x + T * d + Q ≤ N) (h0 : 0 ≤ T') (hT' : T' ≤ T)
    (ho : |o| ≤ q - 1) : 0 < x + T' * d + o ∧ x + T' * d + o < N := by
  have ho' := abs_le.mp ho
  rcases le_total 0 d with hd | hd
  · have h1 : 0 ≤ T' * d := mul_nonneg h0 hd
    have h2 : 0 ≤ (T - T') * d := mul_nonneg (by linarith) hd
    constructor <;> nlinarith
  · have h1 : T' * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 hd
    have h2 : (T - T') * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hd
    constructor <;> nlinarith

/-- The drift data and the safe jump. -/
theorem jump_safe {N : ℕ} {t : Tab k} (hv : t.Valid) {s : ℕ} (hl : Lookback t s)
    (x : Fin k → ℕ) (hfar : ∀ h, 2 * t.q + 2 < x h ∧ 2 * t.q + 2 < N - x h) :
    0 < jper t s ∧ jper t s ≤ t.q ∧ (∀ h, |hdr t s h| ≤ jper t s) ∧
    ∀ T : ℕ, (∀ h, ((t.q : ℤ) + 1 ≤ x h + T * hdr t s h ∧
        (x h : ℤ) + T * hdr t s h + (t.q + 1) ≤ N)) →
      runS N t (s, x) (T * jper t s) = some (s, fun h => ((x h : ℤ) + T * hdr t s h).toNat) := by
  obtain ⟨F, hp0, hpq, hps⟩ := exists_period hv hl
  have per : ∀ m, F.mvZ (m + jper t s) = F.mvZ m := fun m => funext (F.mvZ_per hps m)
  have hD : ∀ h, Hit.Dsum F.mvZ (jper t s) h = hdr t s h := by
    intro h
    unfold Hit.Dsum hdr
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [FRun.mvZ, (frun_orb F m).2]
  have hdabs : ∀ h, |hdr t s h| ≤ jper t s := by
    intro h
    rw [← hD]
    exact opre_abs F.mvZ_abs (jper t s) h
  refine ⟨hp0, hpq, hdabs, ?_⟩
  intro T hT
  have hint : ∀ i, 0 < x i ∧ x i < N := fun i => by
    have := hfar i
    constructor <;> omega
  have key := run_interior N t F x hint (T * jper t s) (by
    intro m hm i
    obtain ⟨T', r, hm', hT', hr⟩ : ∃ T' r, m = T' * jper t s + r ∧ T' ≤ T ∧ r < jper t s :=
      ⟨m / jper t s, m % jper t s, (Nat.div_add_mod' m _).symm,
        by
          have : m / jper t s < T := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hm)
          omega,
        Nat.mod_lt _ hp0⟩
    subst hm'
    rw [Hit.pos_periodic per T' r i, hD i]
    have hf := hfar i
    have hTi := hT i
    have ho := opre_abs F.mvZ_abs r i
    have := walk_bound (x i) (hdr t s i) (Hit.Opre F.mvZ r i) T' T ((t.q : ℤ) + 1) t.q N rfl
      (by omega) (by omega) hTi.1 hTi.2 (by positivity) (by exact_mod_cast hT')
      (by
        have : (r : ℤ) ≤ t.q - 1 := by omega
        linarith)
    exact this)
  obtain ⟨hrun, _⟩ := key
  have hσ : F.σ (T * jper t s) = s := by
    have := F.σ_mul_add hps T 0
    rw [add_zero] at this
    rw [this, F.σ0]
  rw [hσ] at hrun
  rw [hrun]
  congr 1
  refine Prod.ext rfl ?_
  funext i
  have := Hit.pos_periodic (x := fun i => (x i : ℤ)) per T 0 i
  rw [add_zero] at this
  show (Hit.pos (fun i => (x i : ℤ)) F.mvZ (T * jper t s) i).toNat = _
  rw [this, hD i]
  simp [Hit.Opre]

/-- With all drifts zero, the run never stops. -/
theorem nodrift_run {N : ℕ} {t : Tab k} (hv : t.Valid) {s : ℕ} (hl : Lookback t s)
    (x : Fin k → ℕ) (hfar : ∀ h, 2 * t.q + 2 < x h ∧ 2 * t.q + 2 < N - x h)
    (hz : ∀ h, hdr t s h = 0) : ∀ n, ∃ c, runS N t (s, x) n = some c := by
  obtain ⟨F, hp0, hpq, hps⟩ := exists_period hv hl
  have per : ∀ m, F.mvZ (m + jper t s) = F.mvZ m := fun m => funext (F.mvZ_per hps m)
  have hD : ∀ h, Hit.Dsum F.mvZ (jper t s) h = hdr t s h := by
    intro h
    unfold Hit.Dsum hdr
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [FRun.mvZ, (frun_orb F m).2]
  have hint : ∀ i, 0 < x i ∧ x i < N := fun i => by
    have := hfar i
    constructor <;> omega
  intro n
  refine ⟨_, (run_interior N t F x hint n (by
    intro m _ i
    have e : m = m / jper t s * jper t s + m % jper t s := (Nat.div_add_mod' m _).symm
    have hr : m % jper t s < jper t s := Nat.mod_lt _ hp0
    have h1 := Hit.pos_periodic (x := fun i => (x i : ℤ)) per (m / jper t s) (m % jper t s) i
    rw [← e, hD i, hz i] at h1
    rw [h1]
    have ho := opre_abs F.mvZ_abs (m % jper t s) i
    have hf := hfar i
    have ho' := abs_le.mp ho
    constructor <;> push_cast <;> omega)).1⟩

end Agafonov.Holzer.Alg
