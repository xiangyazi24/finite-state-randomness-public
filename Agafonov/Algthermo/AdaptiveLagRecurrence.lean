import Agafonov.Algthermo.AdaptiveStateRecurrence
import Agafonov.NormalityDimension
import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Recurrence for bounded trailer lag

A finite clock and a finite buffer of leader letters reproduce the
pre-read states of a controller whose trailer lag becomes constant.
Recurrence of a finite automaton on a normal stream then transfers to
its state projection.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead

/-- Cofinal visits to a subset of a finite state space imply cofinal
visits to one member of that subset. -/
private theorem recurrentProjectedValue {Q : Type*} [Fintype Q]
    (f : ℕ → Q) (P : Q → Prop)
    (h : ∀ K, ∃ n ≥ K, P (f n)) :
    ∃ r, P r ∧ ∀ K, ∃ n ≥ K, f n = r := by
  classical
  by_cases he : ∃ r, P r ∧ ∀ K, ∃ n ≥ K, f n = r
  · exact he
  · have havoids (r : Q) : ∀ᶠ n : ℕ in atTop, P r → f n ≠ r := by
      by_cases hp : P r
      · have hnot : ¬ ∀ K, ∃ n ≥ K, f n = r :=
          fun hr => he ⟨r, hp, hr⟩
        obtain ⟨K, hK⟩ := not_forall.mp hnot
        filter_upwards [eventually_ge_atTop K] with n hn
        intro _ hnr
        exact hK ⟨n, hn, hnr⟩
      · exact Filter.Eventually.of_forall (fun _ hpr => (hp hpr).elim)
    have hall : ∀ᶠ n : ℕ in atTop, ∀ r : Q, P r → f n ≠ r :=
      eventually_all.mpr havoids
    obtain ⟨K, hK⟩ := eventually_atTop.mp hall
    obtain ⟨n, hn, hp⟩ := h K
    exact (hK n hn (f n) hp rfl).elim

/-- Full adaptive two-head dimension implies ordinary normality.
The oblivious embedding and deletion of an oblivious head suffice. -/
theorem dimensionNormal_isNormal {b : ℕ} (hb : 2 ≤ b)
    (x : ℕ → Fin b) (hx : DimensionNormal 2 x) :
    IsNormal x := by
  change adim 2 {x} = 1 at hx
  have htwo : (1 : ℝ) ≤ dimH 2 {x} := by
    calc
      1 = adim 2 {x} := hx.symm
      _ ≤ dimH 2 {x} := adim_le_dimH hb (by decide) {x}
  have hone : (1 : ℝ) ≤ dimH 1 {x} :=
    htwo.trans (dimH_succ_le (h := 1) hb (by decide) {x})
  have heq : dimH 1 {x} = 1 :=
    le_antisymm (dimH_le_one hb (by decide) {x}) hone
  rw [dimH_one_eq_finiteStateDimension hb x] at heq
  exact (finiteStateDimension_uniform_eq_one_iff_normal hb x).mp heq

private def lagClock (N n : ℕ) : Fin (N + 1) :=
  ⟨min n N, by omega⟩

private theorem lagClock_succ (N n : ℕ) :
    lagClock N ((lagClock N n).val + 1) = lagClock N (n + 1) := by
  apply Fin.ext
  change min (min n N + 1) N = min (n + 1) N
  omega

/-- At time n the buffer contains the last d leader letters, padded at
negative addresses with the initial tape letter. The empty buffer is
permitted. -/
private def lagBuffer {b : ℕ} (d : ℕ) (x : ℕ → Fin b) (n : ℕ) :
    Fin d → Fin b :=
  fun i => x (n + i.val - d)

private def lagShift {b d : ℕ}
    (B : Fin d → Fin b) (a : Fin b) : Fin d → Fin b :=
  fun i => if h : i.val + 1 < d then B ⟨i.val + 1, h⟩ else a

private theorem lagBuffer_succ {b : ℕ}
    (d : ℕ) (x : ℕ → Fin b) (n : ℕ) :
    lagShift (lagBuffer d x n) (x n) = lagBuffer d x (n + 1) := by
  funext i
  unfold lagShift lagBuffer
  split
  · change x (n + (i.val + 1) - d) = x (n + 1 + i.val - d)
    exact congrArg x (by omega)
  · rename_i h
    have hi := i.isLt
    apply congrArg x
    omega

/-- An eventually constant lag can be simulated by a finite letter
automaton on the original normal stream. The clock supplies the finite
initial trailer observations. At lag zero the transition reads the
current leader letter twice; no current letter is stored in a pre-read
betting state. -/
theorem eventuallyConstantLagRecurrence {b q : ℕ}
    (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (s : Fin q)
    (hx : IsNormal x) (N d : ℕ)
    (hstable : ∀ n, N ≤ n → G.position x n 0 = n - d)
    (hr : ∀ K, ∃ n ≥ K, G.betState x n = s) :
    PositiveDensity (fun n => G.betState x n = s) := by
  let side : Fin (N + 1) → (Fin d → Fin b) → Fin b → Fin b :=
    fun c B a =>
      if c.val < N then x (G.position x c.val 0)
      else if hd : 0 < d then B ⟨0, hd⟩ else a
  let next : (Fin q × Fin (N + 1) × (Fin d → Fin b)) → Fin b →
      (Fin q × Fin (N + 1) × (Fin d → Fin b)) :=
    fun st a =>
      ((G.step st.1 (fun _ : Fin 1 => side st.2.1 st.2.2 a) a).1,
        lagClock N (st.2.1.val + 1), lagShift st.2.2 a)
  let start : Fin q × Fin (N + 1) × (Fin d → Fin b) :=
    (G.start, lagClock N 0, lagBuffer d x 0)
  have hside (n : ℕ) :
      side (lagClock N n) (lagBuffer d x n) (x n) =
        x (G.position x n 0) := by
    by_cases hn : n < N
    · have hval : (lagClock N n).val = n :=
        Nat.min_eq_left (le_of_lt hn)
      simp [side, hval, hn]
    · have hN : N ≤ n := le_of_not_gt hn
      have hval : (lagClock N n).val = N := Nat.min_eq_right hN
      rw [hstable n hN]
      by_cases hd : 0 < d
      · simp [side, hval, hd, lagBuffer]
      · calc
          _ = x n := by simp [side, hval, hd]
          _ = x (n - d) := congrArg x (by omega)
  have hobs (n : ℕ) :
      (fun _ : Fin 1 => side (lagClock N n) (lagBuffer d x n) (x n)) =
        (fun i : Fin 1 => x (G.position x n i)) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hside n
  have hrun (n : ℕ) :
      finiteLetterRun next start x n =
        (G.betState x n, lagClock N n, lagBuffer d x n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [finiteLetterRun_succ, ih]
        change
          ((G.step (G.betState x n)
            (fun _ : Fin 1 => side (lagClock N n) (lagBuffer d x n) (x n))
            (x n)).1, lagClock N ((lagClock N n).val + 1),
            lagShift (lagBuffer d x n) (x n)) =
          (G.betState x (n + 1), lagClock N (n + 1),
            lagBuffer d x (n + 1))
        apply Prod.ext
        · exact congrArg
            (fun obs : Fin 1 → Fin b =>
              (G.step (G.betState x n) obs (x n)).1) (hobs n)
        · exact Prod.ext (lagClock_succ N n) (lagBuffer_succ d x n)
  have hrec : ∀ K, ∃ n ≥ K, (finiteLetterRun next start x n).1 = s := by
    intro K
    obtain ⟨n, hn, hs⟩ := hr K
    refine ⟨n, hn, ?_⟩
    rw [hrun n]
    exact hs
  obtain ⟨r, hrs, hrr⟩ := recurrentProjectedValue
    (finiteLetterRun next start x) (fun st => st.1 = s) hrec
  apply positiveDensity_mono
    (finiteLetterRun_recurrence hb next start x r hx hrr)
  intro n hn
  have he := congrArg Prod.fst hn
  rw [hrun n] at he
  exact he.trans hrs

/-- The bounded-gap case needs only ordinary normality. -/
theorem boundedTrailerGapRecurrence {b q : ℕ}
    (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (s : Fin q)
    (hx : IsNormal x)
    (hbounded : ∃ B, ∀ n, trailerGap G x n ≤ B)
    (hr : ∀ K, ∃ n ≥ K, G.betState x n = s) :
    PositiveDensity (fun n => G.betState x n = s) := by
  obtain ⟨N, d, hstable⟩ :=
    boundedTrailerGap_eventually_position G x hbounded
  exact eventuallyConstantLagRecurrence hb G x s hx N d hstable hr

/-- The two finite-clock cases of adaptive state recurrence. -/
theorem boundedClockRecurrence {b q : ℕ}
    (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : DimensionNormal 2 x)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) (s : Fin q)
    (hr : ∀ N, ∃ n ≥ N, G.betState x n = s)
    (hbounded : (∃ B, ∀ n, G.position x n 0 ≤ B) ∨
      (∃ B, ∀ n, trailerGap G x n ≤ B)) :
    PositiveDensity (fun n => G.betState x n = s) := by
  have hn := dimensionNormal_isNormal hb x hx
  rcases hbounded with hp | hg
  · exact boundedTrailerRecurrence hb G x s hn hp hr
  · exact boundedTrailerGapRecurrence hb G x s hn hg hr

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.dimensionNormal_isNormal
#print axioms Agafonov.Algthermo.eventuallyConstantLagRecurrence
#print axioms Agafonov.Algthermo.boundedTrailerGapRecurrence
#print axioms Agafonov.Algthermo.boundedClockRecurrence
