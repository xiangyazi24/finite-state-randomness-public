module
public import Agafonov.Closing.Holzer3.MidpointDepth
public import Agafonov.Holzer.LayerGapConfigSlots
@[expose] public section

/-!
# Depth of the balanced actual-input configuration simulation

In the configuration graph for Holzer (2002), Theorem 8, each edge depends
on at most k real input bits. Compile those edges to Boolean formulas and
compose them at balanced time midpoints, retaining the two verdict slots.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

/-- The formula reading input cell `p`, with the two end markers read as false. -/
def cellFormula {n : ℕ} (p : Fin (n+2)) : HolzerFormula n :=
  if h : 0 < p.val ∧ p.val < n+1 then .var ⟨p.val-1, by omega⟩ else .const false

private theorem cellFormula_depth {n : ℕ} (p : Fin (n+2)) : (cellFormula p).depth = 0 := by
  unfold cellFormula
  split <;> rfl

/-- The formula evaluating a test of the head view at the cells addressed by `p`. -/
def viewFormula {n : ℕ} : (k : ℕ) → AdviceAddress k n →
    ((Fin k → Bool) → Bool) → HolzerFormula n
  | 0, _, test => .const (test Fin.elim0)
  | k+1, p, test =>
    .disj (.conj (.neg (cellFormula (p 0)))
      (viewFormula k (fun i => p i.succ) (fun v => test (Fin.cons false v))))
      (.conj (cellFormula (p 0))
        (viewFormula k (fun i => p i.succ) (fun v => test (Fin.cons true v))))

private theorem viewFormula_eval {n : ℕ} (x : Fin n → Bool) (k : ℕ) (p : AdviceAddress k n)
    (test : (Fin k → Bool) → Bool) :
    (viewFormula k p test).eval x = test (adviceBit x p) := by
  induction k with
  | zero =>
    exact congrArg test (funext fun i => Fin.elim0 i)
  | succ k ih =>
    have he : (cellFormula (p 0)).eval x = adviceBit x p 0 := by
      unfold cellFormula adviceBit
      split <;> rfl
    have hv : Fin.cons (adviceBit x p 0) (adviceBit x (fun i : Fin k => p i.succ)) =
        adviceBit x p := by
      funext i
      exact Fin.cases (by rfl) (fun _ => rfl) i
    simp only [viewFormula, HolzerFormula.eval, ih, he]
    refine Eq.trans ?_ (congrArg test hv)
    cases adviceBit x p 0 <;> simp

private theorem viewFormula_depth {n : ℕ} (k : ℕ) (p : AdviceAddress k n)
    (test : (Fin k → Bool) → Bool) : (viewFormula k p test).depth ≤ 3*k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have h₀ := ih (fun i => p i.succ) (fun v => test (Fin.cons false v))
    have h₁ := ih (fun i => p i.succ) (fun v => test (Fin.cons true v))
    simp only [viewFormula, HolzerFormula.depth, cellFormula_depth, Nat.mul_succ]
    omega

/-- The successor slots of a configuration under a given head view. -/
def viewEdge {k q n : ℕ} (M : HolzerMachine Bool k q) (c : HolzerConfig k q n)
    (v : AdviceBits k) : PruningSlot k q n → Prop
  | .inl d => ∃ a, HolzerEnabled M.instruction c.state (adviceView c.pos v) a ∧
      d.state = a.1 ∧ ∀ i, Int.ofNat (d.pos i).val = Int.ofNat (c.pos i).val + HolzerOffset (a.2 i)
  | .inr b => (¬ ∃ a, HolzerEnabled M.instruction c.state (adviceView c.pos v) a) ∧
      b = decide (c.state ∈ M.final)

/-- One configuration edge, with queries at the actual head positions. -/
def configurationEdgeFormula {k q n : ℕ} (M : HolzerMachine Bool k q) :
    PruningSlot k q n → PruningSlot k q n → HolzerFormula n := by
  classical
  exact fun s z => match s, z with
    | .inl c, r => viewFormula k c.pos (fun v => decide (viewEdge M c v r))
    | .inr _, .inl _ => .const false
    | .inr b, .inr d => .const (decide (d = b))

/-- A formula edge uses one assignment for all heads, including repeated
queries at the same position. -/
theorem configurationEdgeFormula_eval {k q n : ℕ} (M : HolzerMachine Bool k q)
    (x : Fin n → Bool) (s r : PruningSlot k q n) :
    (configurationEdgeFormula M s r).eval x = true ↔ pruningStep M x s r := by
  classical
  cases s with
  | inl c =>
    simp only [configurationEdgeFormula, viewFormula_eval, decide_eq_true_iff]
    cases r <;> rfl
  | inr b => cases r <;> simp [configurationEdgeFormula, HolzerFormula.eval, pruningStep]

/-- The cost of a configuration edge is bounded solely by the head count. -/
theorem configurationEdgeFormula_depth {k q n : ℕ} (M : HolzerMachine Bool k q)
    (s r : PruningSlot k q n) : (configurationEdgeFormula M s r).depth ≤ 3*k := by
  classical
  cases s with
  | inl c => exact viewFormula_depth k c.pos _
  | inr b => cases r <;> exact Nat.zero_le _

/-- The pruning slot with index `j`: a configuration, or one of the two verdicts. -/
def configurationSlotAt (k q n j : ℕ) : PruningSlot k q n :=
  if h : j < layerGapConfigCount k q n then .inl ((layerGapConfigEquiv k q n).symm ⟨j,h⟩)
  else .inr (decide (j = layerGapConfigCount k q n + 1))

private theorem configurationSlotAt_covers (k q n b : ℕ) (hw : q*(n+2)^k+2 ≤ 2^b)
    (s : PruningSlot k q n) : ∃ j < 2^b, configurationSlotAt k q n j = s := by
  change layerGapConfigCount k q n + 2 ≤ _ at hw
  cases s with
  | inl c =>
    let u := layerGapConfigEquiv k q n c
    have hu := u.isLt
    refine ⟨u.val, by omega, ?_⟩
    simp only [configurationSlotAt, dite_eq_left hu]
    exact congrArg Sum.inl ((layerGapConfigEquiv k q n).symm_apply_apply c)
  | inr b =>
    cases b with
    | false => exact ⟨layerGapConfigCount k q n, by omega, by simp [configurationSlotAt]⟩
    | true => exact ⟨layerGapConfigCount k q n+1, by omega, by simp [configurationSlotAt]⟩

/-- The balanced configuration formula starts at the actual initial
configuration and checks the accepting latch after 2^h transitions. -/
def configurationMidpoint {k q : ℕ} (M : HolzerMachine Bool k q) (n b h : ℕ) : HolzerFormula n :=
  balancedMidpoint (configurationSlotAt k q n) b (configurationEdgeFormula M) h
    (.inl (HolzerInitial M.start)) (.inr true)

/-- At or above the configuration-count cutoff the formula recognizes the
machine on its actual input. Both exponents use input-length bookkeeping. -/
theorem configurationMidpoint_correct {k q : ℕ} (M : HolzerMachine Bool k q) (w : List Bool)
    (b h : ℕ) (hw : q*(w.length+2)^k+2 ≤ 2^b) (ht : q*(w.length+2)^k ≤ 2^h) :
    (configurationMidpoint M w.length b h).eval (HolzerBPInput w) = true ↔
      HolzerUniformAccepts M w := by
  rw [configurationMidpoint, balancedMidpoint_eval _ _ (configurationSlotAt_covers _ _ _ _ hw)]
  have he : (fun u v : PruningSlot k q w.length =>
      (configurationEdgeFormula M u v).eval (HolzerBPInput w) = true) =
      pruningStep M (HolzerBPInput w) := by
    funext u v
    exact propext (configurationEdgeFormula_eval M _ u v)
  rw [he, pruningPath_verdict_iff, ← pruningPath_accepts_iff, pruningPath_verdict_iff]
  constructor
  · rintro ⟨t, _, c, hc, hb⟩
    obtain ⟨u, hu, hr⟩ := Logspace.heads_run_short M w c ⟨t,hc.1⟩
    exact ⟨u, hu, c, ⟨hr, (Logspace.heads_uniform_blocked M w u c).mpr
      ((Logspace.heads_uniform_blocked M w t c).mp hc.2)⟩, hb⟩
  · rintro ⟨t, hu, c, hc, hb⟩
    exact ⟨t, lt_of_lt_of_le hu ht, c, hc, hb⟩

/-- The balanced construction has a multiplicative width-logarithm cost.
The lower bound measures this formula even when the language is simple. -/
theorem configurationMidpoint_depth {k q : ℕ} (M : HolzerMachine Bool k q) (n b h : ℕ) :
    (b+1)*h ≤ (configurationMidpoint M n b h).depth ∧
      (configurationMidpoint M n b h).depth ≤ 3*k+(b+1)*h :=
  balancedMidpoint_depth _ _ _ _ (configurationEdgeFormula_depth M) _ _ _

/-- For every positive head count the full configuration midpoint family
exceeds every logarithmic depth constant. This is a bound on the specific
construction for each machine, irrespective of its recognized language. -/
theorem configurationMidpoint_exceeds_logDepth {k q : ℕ} (M : HolzerMachine Bool k q)
    (hk : 0 < k) (C : ℕ) : ∃ n, ∀ b h,
      q*(n+2)^k+2 ≤ 2^b → q*(n+2)^k ≤ 2^h →
      C*(Nat.log 2 (n+1)+1) < (configurationMidpoint M n b h).depth := by
  let m := C+1
  let n := 2^m-1
  have hpow : 0 < 2^m := Nat.two_pow_pos m
  have hn : n+1 = 2^m := by dsimp [n]; omega
  have hq : 1 ≤ q := by have := M.start.isLt; omega
  have hsmall : 2^m < q*(n+2)^k := calc
    2^m < n+2 := by omega
    _ ≤ (n+2)^k := Nat.le_self_pow (by omega) _
    _ ≤ q*(n+2)^k := by simpa using Nat.mul_le_mul_right ((n+2)^k) hq
  refine ⟨n, fun b h hw ht => ?_⟩
  have hb : m < b := by
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < 2) he
    omega
  have hh : m < h := by
    by_contra! he
    have := Nat.pow_le_pow_right (by decide : 0 < 2) he
    omega
  rw [hn, Nat.log_pow (by decide : 1 < (2 : ℕ))]
  refine lt_of_lt_of_le ?_ (configurationMidpoint_depth M n b h).1
  calc
    C*(m+1) < (b+1)*(m+1) := Nat.mul_lt_mul_of_pos_right (by dsimp [m] at hb; omega) (by omega)
    _ ≤ (b+1)*h := Nat.mul_le_mul_left _ (by omega)

end

end Agafonov.Closing.Holzer3
