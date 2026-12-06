module
public import Agafonov.Algthermo.Heads.SelectorCorridor
public import Mathlib.Tactic.Linarith
@[expose] public section

/-!
# Geometric stage gates for the adaptive corridor

The diverging case of *Selection-based multi-head Kamae–Weiss*
(§3.14.7) places its adaptive trailer in a quiet corridor. A
rational subcone and geometric stage spacings leave a full
interval of fresh corridor symbols before every open stage.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter

/-- Start of the next active stage. -/
def corridorStageStart (K j : ℕ) : ℕ := K^(j+1)

/-- A stage has a fixed positive fraction of its starting time
available to its active leader and corridor. -/
def corridorStageWidth (K j : ℕ) : ℕ := K^j

/-- The gate tests both trailer distances using read-before
positions at the stage entrance. -/
def corridorStageGate (K M j pos : ℕ) : Prop :=
  let start := corridorStageStart K j
  let margin := start/M
  margin ≤ pos ∧ pos+margin ≤ start

/-- Any open geometric gate places all positions of its finite
corridor beyond the entire preceding stage and before its leader. -/
theorem corridorStageGate_quiet (K M j pos : ℕ) (hM : 0 < M) (hK : 4*M ≤ K)
    (hgate : corridorStageGate K M (j+1) pos) :
    let old := corridorStageStart K j+corridorStageWidth K j
    let start := corridorStageStart K (j+1)
    let width := corridorStageWidth K (j+1)
    old < pos ∧ pos+width+1 ≤ start ∧ ∀ i ≤ width, old < pos+i ∧ pos+i < start := by
  intro old start width
  have hK₀ : 0 < K := by omega
  have hW : 0 < width := Nat.pow_pos hK₀
  have hS : start = K*width := by
    unfold start corridorStageStart width corridorStageWidth
    rw [pow_succ']
  have hprev : old ≤ 2*width := by
    change corridorStageStart K j+K^j ≤ 2*width
    have H : K^j ≤ width := by
      unfold width corridorStageWidth
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ hK₀
    change width+K^j ≤ 2*width
    omega
  have hmargin : 4*width ≤ start/M := by
    apply (Nat.le_div_iff_mul_le hM).2
    rw [hS,show 4*width*M = (4*M)*width by ring]
    exact Nat.mul_le_mul_right width hK
  exact corridor_inside_quiet_zone old start pos width (start/M) (by omega)
    hgate.1 hgate.2 (by omega)

/-- A real linear cone contains a rational gate with denominator
chosen independently of the tape. -/
theorem corridorStageGate_of_linear_cone (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∀ K j p : ℕ,
      let a := corridorStageStart K j
      ε*(a : ℝ) ≤ p → (p : ℝ)+ε*(a : ℝ) ≤ a → corridorStageGate K M j p := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
  have hM₀ : 0 < M := Nat.cast_pos.mp ((by positivity : 0 < 1/ε).trans hM)
  refine ⟨M,hM₀,?_⟩
  intro K j p a hlo hhi
  have hM' : 1 ≤ ε*(M : ℝ) := by
    have H := (div_lt_iff₀ hε).1 hM
    linarith
  have hd : ((a/M : ℕ) : ℝ) ≤ ε*(a : ℝ) := by
    apply (le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hM₀))
    have H : ((a/M : ℕ) : ℝ)*(M : ℝ) ≤ a := by exact_mod_cast Nat.div_mul_le_self a M
    have H' := mul_le_mul_of_nonneg_left hM' (Nat.cast_nonneg (α := ℝ) a)
    nlinarith only [H,H']
  refine ⟨?_,?_⟩
  · exact_mod_cast hd.trans hlo
  · exact_mod_cast (add_le_add le_rfl hd).trans hhi

end Agafonov.Algthermo.Heads
