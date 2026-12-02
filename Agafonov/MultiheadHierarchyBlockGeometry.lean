import Agafonov.MultiheadHierarchyCommon
import Agafonov.MultiheadHierarchyDirectionAssembly
import Agafonov.MultiheadHierarchySlopes
import Agafonov.MultiheadPositionalSpeed
import Agafonov.MultiheadHierarchyBoundedCorridors
import Agafonov.MultiheadHierarchyExternalPaths
import Agafonov.MultiheadHierarchyExpansion
import Mathlib.Tactic.Linarith

/-!
# Uniform block geometry for the multi-head hierarchy

Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*,
arXiv:2509.22912v2, Theorem 5.1.

For each finite-state gambler and each inverse-depth bound, a single
rational slope and a single prime direction work for every sufficiently
large endpoint. The selected set may depend on the missing direction.
The positional approximation is uniform in time, and speed-one heads
cannot report in the external part of a sufficiently late block.
-/

namespace Agafonov

open MultiheadSequenceMap
open MultiheadHierarchyDirection
open MultiheadHierarchyExpansion

/-- Every report in a block is determined by the revealed source stream
and not by the hidden pivot assignment.

The proof separates speed-one heads, whose bounded lag prevents them
from reporting before the block start, from slower heads, whose positions
are excluded from the inverse closure. Outside that closure the
sequence-map coordinate is independent of the hidden pivot bits. -/
theorem external_reports_exist {h t q : ℕ}
    (C : BlockData h)
    (G : MultiheadGambler Bool (Fin t) (Fin q) (h - 1))
    (c : ℕ) (sigma : Fin (h - 1) → ℚ)
    (hsigma : ∀ i, sigma i ≤ 1)
    (happrox : ∀ i t,
      |(G.position t i : ℚ) - sigma i * (t : ℚ)| ≤ (c : ℚ))
    (hslow : ∀ t i, C.b ≤ t → t ≤ C.n → sigma i < 1 →
      G.position t i ∉
        inverseClosure C.primes.schedule.period C.primes.schedule.rate
          C.direction.val C.d C.b C.n)
    (u : ℕ → Bool) :
    ∃ ext : ℕ → Fin (h - 1) → Bool,
      ∀ (bits : Fin C.rank → Bool) t i, C.b ≤ t → t ≤ C.n →
        G.position t i < C.b - c →
        ext t i =
          F C.primes.schedule C.selected (C.source u bits) (G.position t i) := by
  classical
  let bits0 : Fin C.rank → Bool := fun _ => false
  refine ⟨fun t i =>
    F C.primes.schedule C.selected (C.source u bits0) (G.position t i), ?_⟩
  intro bits t i hbt htn hpos
  by_cases hi : sigma i < 1
  · exact
      (MultiheadHierarchyExternalPaths.source_image_eq_outside
        C u bits bits0 (G.position t i) (hslow t i hbt htn hi)).symm
  · have hs : sigma i = 1 := le_antisymm (hsigma i) (le_of_not_gt hi)
    have hlow : (t : ℚ) - (c : ℚ) ≤ (G.position t i : ℚ) := by
      have h := (abs_le.mp (happrox i t)).1
      rw [hs] at h
      linarith
    have hnat : t - c ≤ G.position t i := by
      by_cases hct : c ≤ t
      · have hcast : ((t - c : ℕ) : ℚ) ≤ (G.position t i : ℚ) := by
          rw [Nat.cast_sub hct]
          exact hlow
        exact_mod_cast hcast
      · omega
    have hblock : C.b - c ≤ G.position t i :=
      le_trans (Nat.sub_le_sub_right hbt c) hnat
    omega

/-- A common block geometry for one gambler and one inverse-depth bound.

The direction is fixed once and for all. Its selected set contains that
direction, and every sufficiently large endpoint has a block
whose external reports are independent of the hidden pivot assignment.
The cutoff also ensures that the positional error constant is no larger
than the block start. -/
structure SelectedBlockGeometry {h t q : ℕ}
    (G : MultiheadGambler Bool (Fin t) (Fin q) (h - 1)) (d : ℕ)
    (selection : Fin h → Finset (Fin h)) where
  gamma : ℚ
  gamma_half : (1 / 2 : ℚ) < gamma
  gamma_lt : gamma < 1
  cutoff : ℕ
  c : ℕ
  direction : Fin h
  data : ∀ n : ℕ, cutoff ≤ n → BlockData h
  data_at : ∀ n hn,
    (data n hn).n = n ∧
    (data n hn).d = d ∧
    (data n hn).b = blockStart gamma n ∧
    c ≤ (data n hn).b
  primes_at : ∀ n hn, (data n hn).primes = hierarchyPrimeSchedule h
  selected_at : ∀ n hn, (data n hn).selected = selection direction
  direction_at : ∀ n hn, (data n hn).direction.val = direction
  external_at : ∀ n hn (u : ℕ → Bool),
    ∃ ext : ℕ → Fin (h - 1) → Bool,
      ∀ (bits : Fin (data n hn).rank → Bool) t i,
        (data n hn).b ≤ t → t ≤ (data n hn).n →
        G.position t i < (data n hn).b - c →
        ext t i =
          F (data n hn).primes.schedule (data n hn).selected
            ((data n hn).source u bits) (G.position t i)

/-- Block geometry for the hierarchy transform with every prime direction selected
(Theorem 5.1). -/
abbrev BlockGeometry {h t q : ℕ}
    (G : MultiheadGambler Bool (Fin t) (Fin q) (h - 1)) (d : ℕ) :=
  SelectedBlockGeometry G d (fun _ => Finset.univ)

/-- Every gambler has a uniform block geometry at each prescribed
inverse depth. The rational slope is chosen above all prime-rate ratios;
the missing-direction theorem then chooses a direction and a common
endpoint cutoff. The selected set must contain the chosen direction
(Theorems 5.1 and 6.1). -/
theorem selectedBlockGeometry_exists {h t q : ℕ} (hh : 1 ≤ h)
    (G : MultiheadGambler Bool (Fin t) (Fin q) (h - 1)) (d : ℕ)
    (selection : Fin h → Finset (Fin h)) (hmem : ∀ j, j ∈ selection j) :
    Nonempty (SelectedBlockGeometry G d selection) := by
  classical
  let P := hierarchyPrimeSchedule h
  let D := G.positionalSpeedData
  obtain ⟨c, _speedCutoff, _ell, hc, hspeed, _speedOne, _speedOneInterval⟩ :=
    MultiheadHierarchySlopes.speedOneLag G D
  have hsigma : ∀ i : Fin (h - 1),
      0 ≤ D.speed i ∧ D.speed i ≤ 1 := by
    intro i
    exact ⟨(hspeed i).1, (hspeed i).2.1⟩
  have happroxQ : ∀ (i : Fin (h - 1)) (t : ℕ),
      |(G.position t i : ℚ) - D.speed i * (t : ℚ)| ≤ (c : ℚ) := by
    intro i t
    have hreal := (hspeed i).2.2 t
    have hreal' :
        |(G.position t i : ℝ) - (D.speed i : ℝ) * (t : ℝ)| ≤
          (c : ℝ) := by
      convert hreal using 1; ring
    exact_mod_cast hreal'

  let slopes : Finset ℚ :=
    Finset.univ.image
      (fun i : Fin h => (P.schedule.rate i : ℚ) /
        (P.schedule.period : ℚ))
  have hslopes : ∀ x : ℚ, x ∈ slopes → x < 1 := by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hx
    have hpq : (0 : ℚ) < (P.schedule.period : ℚ) := by
      exact_mod_cast P.schedule.period_pos
    have hrate : (P.schedule.rate i : ℚ) < (P.schedule.period : ℚ) := by
      exact_mod_cast P.schedule.rate_lt i
    exact (div_lt_one hpq).2 hrate
  obtain ⟨lower, hhalfLower, hlower, hprimeLower⟩ :=
    MultiheadHierarchyDirection.chooseRationalGamma
      (1 / 2 : ℚ) (by norm_num) slopes hslopes
  have hprime : ∀ i : Fin h,
      (P.schedule.rate i : ℚ) / (P.schedule.period : ℚ) < lower := by
    intro i
    exact hprimeLower _ (Finset.mem_image.mpr
      ⟨i, Finset.mem_univ i, rfl⟩)

  obtain ⟨K, hK⟩ := bounded_inverse_corridors P d
  obtain ⟨gamma, j, n0, hglow, hgup, hn0, hspeedBelow, havoid⟩ :=
    MultiheadHierarchyDirectionAssembly.boundedMissingDirection
      h hh P.schedule.period P.schedule.rate P.period_prime
      P.rate_prime P.rate_strictMono.injective P.schedule.rate_lt
      d K c D.speed (fun i t => G.position t i)
      lower hlower hsigma happroxQ

  have hgammaHalf : (1 / 2 : ℚ) < gamma :=
    lt_trans hhalfLower hglow
  let cutoff : ℕ := max n0 (2 * c)

  have hfloorB (n : ℕ) :
      gamma * (n : ℚ) < (blockStart gamma n : ℚ) := by
    have hreal :
        (gamma : ℝ) * (n : ℝ) < (blockStart gamma n : ℝ) := by
      dsimp [blockStart]
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    exact_mod_cast hreal

  have hblockError (n : ℕ) (hn : cutoff ≤ n) :
      c ≤ blockStart gamma n := by
    have h2c : 2 * c ≤ n :=
      (le_max_right n0 (2 * c)).trans hn
    have h2cR : (2 : ℝ) * (c : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast h2c
    have hhalfR : (1 / 2 : ℝ) < (gamma : ℝ) := by
      have h' := (Rat.cast_lt (K := ℝ)).2 hgammaHalf
      simpa using h'
    have harg : (c : ℝ) ≤ (gamma : ℝ) * (n : ℝ) := by
      nlinarith
    have hfloor : c ≤ ⌊(gamma : ℝ) * (n : ℝ)⌋₊ :=
      (Nat.le_floor_iff (by positivity)).2 harg
    dsimp [blockStart]
    omega

  let data : ∀ n : ℕ, cutoff ≤ n → BlockData h :=
    fun n hn =>
      { primes := P
        selected := selection j
        direction := ⟨j, hmem j⟩
        b := blockStart gamma n
        n := n
        d := d
        b_pos := by
          dsimp [blockStart]
          omega
        b_le_n := by
          have hnpos : 0 < n := by
            have : 1 ≤ n0 := hn0
            have hcut : n0 ≤ n := (le_max_left n0 (2 * c)).trans hn
            omega
          have hgammaR : (gamma : ℝ) < 1 := by
            exact_mod_cast hgup
          have hreal : (gamma : ℝ) * (n : ℝ) < (n : ℝ) := by
            have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
            nlinarith
          have hfloor :
              ⌊(gamma : ℝ) * (n : ℝ)⌋₊ < n :=
            (Nat.floor_lt' (by omega : n ≠ 0)).2 hreal
          dsimp [blockStart]
          omega
        separated := by
          have hnpos : 0 < n := by
            have hcut : n0 ≤ n :=
              (le_max_left n0 (2 * c)).trans hn
            omega
          have hpq : (0 : ℚ) < (P.schedule.period : ℚ) := by
            exact_mod_cast P.schedule.period_pos
          have hnq : (0 : ℚ) < (n : ℚ) := by
            exact_mod_cast hnpos
          have hrate :
              (P.schedule.rate j : ℚ) <
                gamma * (P.schedule.period : ℚ) :=
            (div_lt_iff₀ hpq).mp (lt_trans (hprime j) hglow)
          have hsepQ :
              (n : ℚ) * (P.schedule.rate j : ℚ) <
                (blockStart gamma n : ℚ) *
                  (P.schedule.period : ℚ) := by
            calc
              (n : ℚ) * (P.schedule.rate j : ℚ) <
                  (n : ℚ) *
                    (gamma * (P.schedule.period : ℚ)) :=
                mul_lt_mul_of_pos_left hrate hnq
              _ = gamma * (n : ℚ) *
                    (P.schedule.period : ℚ) := by ring
              _ < (blockStart gamma n : ℚ) *
                    (P.schedule.period : ℚ) :=
                mul_lt_mul_of_pos_right (hfloorB n)
                  hpq
          exact_mod_cast hsepQ }

  refine ⟨{
    gamma := gamma
    gamma_half := hgammaHalf
    gamma_lt := hgup
    cutoff := cutoff
    c := c
    direction := j
    data := data
    data_at := ?_
    primes_at := ?_
    selected_at := ?_
    direction_at := ?_
    external_at := ?_
  }⟩
  · intro n hn
    exact ⟨rfl, rfl, rfl, hblockError n hn⟩
  · intro n hn
    rfl
  · intro n hn
    rfl
  · intro n hn
    rfl
  · intro n hn u
    let C := data n hn
    have hslow :
        ∀ t i, C.b ≤ t → t ≤ C.n → D.speed i < 1 →
          G.position t i ∉
            inverseClosure C.primes.schedule.period
              C.primes.schedule.rate C.direction.val C.d C.b C.n := by
      intro t i hbt htn hi hx
      have hnpos : 0 < n := by
        have hcut : n0 ≤ n :=
          (le_max_left n0 (2 * c)).trans hn
        omega
      have hstart : gamma * (n : ℚ) < (t : ℚ) :=
        lt_of_lt_of_le (hfloorB n) (by exact_mod_cast hbt)
      have hxle : G.position t i ≤ n :=
        (G.position_le t i).trans htn
      obtain ⟨tau, htau, hcorr⟩ :=
        hK j (blockStart gamma n) n gamma
          hgammaHalf (hfloorB n) hnpos
          (G.position t i) hxle hx
      have hnot :=
        havoid n ((le_max_left n0 (2 * c)).trans hn)
          i t hi hstart htn tau htau
      exact hnot hcorr
    obtain ⟨ext, hext⟩ :=
      external_reports_exist C G c D.speed
        (fun i => (hsigma i).2) happroxQ
        (by
          intro t i hbt htn hi
          simpa [C, data] using hslow t i hbt htn hi)
        u
    exact ⟨ext, by simpa [C, data] using hext⟩

/-- Every gambler admits a uniform block geometry for the full parity transform
(Theorem 5.1). -/
theorem blockGeometry_exists {h t q : ℕ} (hh : 1 ≤ h)
    (G : MultiheadGambler Bool (Fin t) (Fin q) (h - 1)) (d : ℕ) :
    Nonempty (BlockGeometry G d) :=
  selectedBlockGeometry_exists hh G d (fun _ => Finset.univ) Finset.mem_univ

#print axioms Agafonov.external_reports_exist
#print axioms Agafonov.selectedBlockGeometry_exists
#print axioms Agafonov.blockGeometry_exists

end Agafonov
