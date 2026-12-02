-- Agafonov/Algthermo/FiniteTurnPreservation.lean
import Agafonov.Algthermo.FiniteTurnControl
import Agafonov.Algthermo.CounterFiniteState
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ENNReal.Real

/-!
# Finite-turn dimension preservation

The finite top-control transition reproduces the successful tail.
A finite clock incorporates the earlier snapshots, and the rational
wager table gives exactly the original mass on every tape prefix.
-/

namespace Agafonov.Algthermo.Storage

open Filter
open scoped BigOperators Classical ENNReal

noncomputable section

/-- The wager determined by the projected betting snapshot. -/
def tapeTopWager (G : PushdownGambler) (x : Tape) (n : ℕ) : Wager :=
  G.bet (tapeTopState G x n).1 (tapeTopState G x n).2

/-- For a successful tape, the finite-word mass is the product of
the actual rational wagers at its pre-read snapshots. -/
theorem successful_mass_eq_topWagers
    (G : PushdownGambler) (x : Tape) (s : ℝ) (strong : Bool)
    (h : succeeds strong G.wordMass s x) (n : ℕ) :
    G.wordMass (prefixList x n) =
      ∏ i : Fin n, ((tapeTopWager G x i.val).weight (x i.val) : ℝ) := by
  have hd := successful_windows_defined G x s strong h n
  unfold PushdownGambler.wordMass mass
  rw [if_pos hd]
  calc
    _ = ∏ i : Fin (prefixList x n).length,
        ((tapeTopWager G x i.val).weight (x i.val) : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      have hi : i.val ≤ n :=
        le_trans i.isLt.le (le_of_eq (prefix_length x n))
      obtain ⟨ht,hmin⟩ := snapshotClock_first G (prefixList x n)
        i.val i.isLt.le hd
      obtain ⟨c,htrace,hstable⟩ := ht
      have hc := Control.snapshot_eq_first_candidate G.toPushdown.control
        G.timing (prefixList x n) i.val
        (snapshotClock G (prefixList x n) i.val) c htrace hstable hmin
      have hown : G.toPushdown.control.snapshot G.timing
          (prefixList x i.val) i.val = some c := by
        rw [Control.snapshot_window_eq G.toPushdown.control G.timing
          x i.val n i.val le_rfl hi]
        exact hc
      have hletter : (prefixList x n).get i = x i.val := by
        simp [prefixList]
      rw [hc,hletter]
      have htop : tapeTopState G x i.val = (c.state,c.top) := by
        exact congrArg (fun o => topControlState G.toPushdown
          (o.getD G.start)) hown
      change ((G.bet c.state c.top).weight (x i.val) : ℝ) =
        ((tapeTopWager G x i.val).weight (x i.val) : ℝ)
      exact congrArg (fun p : TopControlState G.toPushdown =>
        ((G.bet p.1 p.2).weight (x i.val) : ℝ)) htop.symm
    _ = _ := congrArg
      (fun m : ℕ => ∏ i : Fin m, ((tapeTopWager G x i.val).weight (x i.val) : ℝ))
      (prefix_length x n)

private theorem wagerControl_fair_factor (W : Wager) (a : Bit) :
    fairLaw.prob a * (2 * (W.weight a : ℝ)) = (W.weight a : ℝ) := by
  change (2 : ℝ)⁻¹ * (2 * (W.weight a : ℝ)) = _
  ring

/-- Any finite letter controller with a rational wager at each
state is a weighted gambler under the binary uniform law. -/
def wagerControlGambler {Q : Type}
    (initial : Q) (next : Q → Bit → Q) (bet : Q → Wager) :
    WeightedGambler fairLaw Q where
  start := initial
  step := next
  factor q a := 2 * ((bet q).weight a : ℝ)
  factor_nonneg q a := mul_nonneg (by norm_num)
    (by exact_mod_cast (bet q).nonneg a)
  fair q := by
    simp_rw [wagerControl_fair_factor]
    exact_mod_cast (bet q).total

theorem wagerControlGambler_wager {Q : Type}
    (initial : Q) (next : Q → Bit → Q) (bet : Q → Wager)
    (q : Q) (a : Bit) :
    (wagerControlGambler initial next bet).wager q a =
      ((bet q).weight a : ℝ) :=
  wagerControl_fair_factor (bet q) a

theorem wagerControlGambler_rational {Q : Type}
    (initial : Q) (next : Q → Bit → Q) (bet : Q → Wager) :
    (wagerControlGambler initial next bet).RationalWagers := by
  intro q a
  exact ⟨(bet q).weight a,
    (wagerControlGambler_wager initial next bet q a).symm⟩

private theorem storage_tape_snoc (x : Tape) (n : ℕ) :
    prefixList x (n+1) = prefixList x n ++ [x n] := by
  calc
    _ = prefixList x n ++ prefixList (fun j => x (n+j)) 1 :=
      prefix_add x n 1
    _ = _ := by simp [prefixList]

/-- One more tape letter multiplies finite-state mass by its actual
pre-read wager, rather than by the normalized betting factor. -/
theorem finiteMass_tape_succ {Q : Type}
    (F : WeightedGambler fairLaw Q) (x : Tape) (n : ℕ) :
    finiteMass F (prefixList x (n+1)) =
      finiteMass F (prefixList x n) *
        F.wager (F.run F.start (prefixList x n)) (x n) := by
  have hw : fairLaw.wordMass (prefixList x (n+1)) =
      fairLaw.wordMass (prefixList x n) * fairLaw.prob (x n) := by
    rw [storage_tape_snoc,LetterDistribution.wordMass_append]
    simp only [LetterDistribution.wordMass_cons,LetterDistribution.wordMass_nil,mul_one]
  unfold finiteMass
  rw [hw,F.capital_prefix_succ]
  unfold WeightedGambler.wager
  ring

/-- A successful finite-turn pushdown mass is matched, on every
prefix of the designated tape, by a rational finite-state mass.
The finite warm-up stores only finitely many actual top snapshots. -/
theorem finiteTurns_exists_finiteMass
    (G : PushdownGambler) (x : Tape) (s : ℝ) (strong : Bool)
    (hfinite : finiteTurns G.toPushdown x)
    (hsuccess : succeeds strong G.wordMass s x) :
    ∃ μ ∈ fsMasses, ∀ n,
      μ (prefixList x n) = G.wordMass (prefixList x n) := by
  obtain ⟨U,hU⟩ := finiteTurns_topControlRead G x s strong hfinite hsuccess
  let Q := Sum (Fin U) (TopControlState G.toPushdown)
  let encode (n : ℕ) : Q :=
    if hn : n < U then Sum.inl ⟨n,hn⟩ else Sum.inr (tapeTopState G x n)
  let top : Q → TopControlState G.toPushdown :=
    Sum.elim (fun i => tapeTopState G x i.val) id
  let bet (q : Q) : Wager := G.bet (top q).1 (top q).2
  let next : Q → Bit → Q :=
    fun q a => match q with
      | Sum.inl i => encode (i.val+1)
      | Sum.inr p => Sum.inr (topControlRead G.toPushdown G.timing p a)
  let F := wagerControlGambler (encode 0) next bet
  have hbet (n : ℕ) : bet (encode n) = tapeTopWager G x n := by
    by_cases hn : n < U
    · have H : encode n = Sum.inl ⟨n,hn⟩ := dif_pos hn
      exact congrArg bet H
    · have H : encode n = Sum.inr (tapeTopState G x n) := dif_neg hn
      exact congrArg bet H
  have hstep (n : ℕ) : next (encode n) (x n) = encode (n+1) := by
    by_cases hn : n < U
    · have H : encode n = Sum.inl ⟨n,hn⟩ := dif_pos hn
      exact congrArg (fun q : Q => next q (x n)) H
    · have H : encode n = Sum.inr (tapeTopState G x n) := dif_neg hn
      have hn' : ¬ n+1 < U := by omega
      have H' : encode (n+1) = Sum.inr (tapeTopState G x (n+1)) :=
        dif_neg hn'
      rw [H,H']
      exact congrArg Sum.inr (hU n (Nat.le_of_not_lt hn))
  have hrun (n : ℕ) : F.run F.start (prefixList x n) = encode n := by
    induction n with
    | zero =>
        calc
          F.run F.start (prefixList x 0) = F.run F.start [] :=
            congrArg (F.run F.start) (prefix_zero x)
          _ = encode 0 := rfl
    | succ n ih =>
        change F.machine.run F.start (prefixList x (n+1)) = _
        rw [storage_tape_snoc,Selector.run_append]
        change F.step (F.run F.start (prefixList x n)) (x n) = _
        rw [ih]
        exact hstep n
  have hwager (n : ℕ) :
      F.wager (F.run F.start (prefixList x n)) (x n) =
        ((tapeTopWager G x n).weight (x n) : ℝ) := by
    rw [hrun]
    change (wagerControlGambler (encode 0) next bet).wager
      (encode n) (x n) = _
    rw [wagerControlGambler_wager,hbet]
  have hmass (n : ℕ) :
      finiteMass F (prefixList x n) =
        ∏ i : Fin n, ((tapeTopWager G x i.val).weight (x i.val) : ℝ) := by
    induction n with
    | zero =>
        simp [finiteMass,WeightedGambler.capital]
    | succ n ih =>
        rw [finiteMass_tape_succ,ih,hwager]
        exact (Fin.prod_univ_castSucc
          (fun i : Fin (n+1) =>
            ((tapeTopWager G x i.val).weight (x i.val) : ℝ))).symm
  letI : Fintype Q := by dsimp [Q]; infer_instance
  refine ⟨finiteMass F,⟨Q,inferInstance,F,
    wagerControlGambler_rational (encode 0) next bet,rfl⟩,?_⟩
  intro n
  exact (hmass n).trans (successful_mass_eq_topWagers G x s strong hsuccess n).symm

/-- Exact conversion between normalized weighted gales and the
storage mass convention on binary words. -/
private theorem storage_finiteMass_gale {Q : Type}
    (F : WeightedGambler fairLaw Q) (s : ℝ) (w : Word) :
    F.galeValue s F.start w = gale (finiteMass F) s w := by
  have hmass :
      fairLaw.wordMass w = (2 : ℝ) ^ (-(w.length : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact LetterDistribution.uniform_wordMass 2 (by decide) w
  unfold WeightedGambler.galeValue gale finiteMass
  rw [hmass, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp :
      -(w.length : ℝ) * (1 - s) =
        s * (w.length : ℝ) + -(w.length : ℝ) := by ring
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  ring

/-- Success on a nonnegative parameter by a rational finite-state
mass gives the corresponding finite-state dimension upper bound. -/
theorem fsDim_le_of_finiteMass_success
    (x : Tape) (s : ℝ) (strong : Bool) (hs : 0 ≤ s)
    (μ : Mass) (hμ : μ ∈ fsMasses)
    (h : succeeds strong μ s x) :
    fsDim strong x ≤ s := by
  rcases hμ with ⟨Q,hQ,F,hF,rfl⟩
  cases strong with
  | false =>
      change finiteStateDimension fairLaw x ≤ s
      apply finiteStateDimension_le_of_mem
      refine ⟨hs,Q,hQ,F,hF,?_⟩
      intro B N
      obtain ⟨n,hn,hgain⟩ :=
        storage_success_cofinal false (finiteMass F) s x h (B+1) N
      refine ⟨n,hn,?_⟩
      rw [storage_finiteMass_gale]
      exact (lt_add_of_pos_right B zero_lt_one).trans_le hgain
  | true =>
      change finiteStateStrongDimension fairLaw x ≤ s
      apply finiteStateStrongDimension_le_of_mem
      refine ⟨hs,Q,hQ,F,hF,?_⟩
      change Tendsto (fun n : ℕ => F.galeValue s F.start (prefixList x n))
        atTop atTop
      change Tendsto (fun n : ℕ => gale (finiteMass F) s (prefixList x n))
        atTop atTop at h
      simpa only [storage_finiteMass_gale] using h

/-- A finite-turn pushdown gambler cannot improve either success
exponent on its designated successful tape. -/
theorem finiteTurns_fsDim_le
    (G : PushdownGambler) (x : Tape) (s : ℝ) (strong : Bool)
    (hfinite : finiteTurns G.toPushdown x)
    (hsuccess : succeeds strong G.wordMass s x) :
    fsDim strong x ≤ s := by
  obtain ⟨μ,hμ,he⟩ := finiteTurns_exists_finiteMass G x s strong hfinite hsuccess
  have hg : (fun n : ℕ => gale μ s (prefixList x n)) =
      (fun n : ℕ => gale G.wordMass s (prefixList x n)) := by
    funext n
    unfold gale
    rw [he n]
  have hsuccess' : succeeds strong μ s x := by
    cases strong with
    | false =>
        change Multihead.Success (gale μ s) x
        intro B
        obtain ⟨n,_,hn⟩ :=
          storage_success_cofinal false G.wordMass s x hsuccess B 0
        refine ⟨n,?_⟩
        have H := congrFun hg n
        rw [H]
        exact hn
    | true =>
        change Tendsto (fun n : ℕ => gale μ s (prefixList x n)) atTop atTop
        rw [hg]
        exact hsuccess
  exact fsDim_le_of_finiteMass_success x s strong
    (pushdown_success_nonneg G x s strong hsuccess) μ hμ hsuccess'

private theorem finiteState_ordinary_mass_success {Q : Type}
    (F : WeightedGambler fairLaw Q) (s : ℝ) (x : Tape)
    (h : F.GaleSucceeds s x) :
    succeeds false (finiteMass F) s x := by
  change Multihead.Success (gale (finiteMass F) s) x
  intro B
  obtain ⟨n,_,hn⟩ := h B 0
  exact ⟨n,by simpa only [storage_finiteMass_gale] using hn.le⟩

private theorem storage_extendedDim_le_success
    (A : Set Mass) (x : Tape) (s : ℝ) (μ : Mass)
    (hμ : μ ∈ A) (hs : 0 ≤ s) (h : succeeds false μ s x) :
    extendedDim false A x ≤ ENNReal.ofReal s := by
  unfold extendedDim
  apply sInf_le
  exact ⟨s,μ,hμ,hs,h,rfl⟩

private theorem storage_dimension_le_success
    (A : Set Mass) (x : Tape) (s : ℝ) (μ : Mass)
    (hμ : μ ∈ A) (hs : 0 ≤ s) (h : succeeds false μ s x) :
    dimension false A x ≤ s := by
  have H := ENNReal.toReal_mono
    (show ENNReal.ofReal s ≠ ⊤ by simp)
    (storage_extendedDim_le_success A x s μ hμ hs h)
  simpa only [dimension,ENNReal.toReal_ofReal hs] using H

/-- Inclusion of finite-state masses gives the finite-state upper
bound for the ordinary real dimension of a class. -/
theorem storage_dimension_le_fsDim (A : Set Mass) (x : Tape)
    (hsub : fsMasses ⊆ A) : dimension false A x ≤ fsDim false x := by
  have hfull : fairLaw.FullSupport := by
    intro a
    change (0 : ℝ) < (2 : ℝ)⁻¹
    positivity
  change dimension false A x ≤ sInf (finiteStateSuccessExponents fairLaw x)
  apply le_csInf (finiteStateSuccessExponents_nonempty
    (by decide : 2 ≤ 2) fairLaw hfull x)
  intro s hs
  rcases hs with ⟨hs,Q,hQ,F,hF,hg⟩
  exact storage_dimension_le_success A x s (finiteMass F)
    (hsub ⟨Q,hQ,F,hF,rfl⟩) hs (finiteState_ordinary_mass_success F s x hg)

/-- A class containing the rational finite-state masses and
realized by universally finite-turn machines has exactly ordinary
finite-state dimension on every tape. -/
theorem finiteTurns_class_dimension (A : Set Mass)
    (hsub : fsMasses ⊆ A)
    (hclass : ∀ μ ∈ A, ∃ G : PushdownGambler,
      μ = G.wordMass ∧ ∀ x, finiteTurns G.toPushdown x)
    (x : Tape) :
    dimension false A x = fsDim false x := by
  apply le_antisymm (storage_dimension_le_fsDim A x hsub)
  have hfull : fairLaw.FullSupport := by
    intro a
    change (0 : ℝ) < (2 : ℝ)⁻¹
    positivity
  obtain ⟨s,hs,Q,hQ,F,hF,hg⟩ :=
    finiteStateSuccessExponents_nonempty (by decide : 2 ≤ 2) fairLaw hfull x
  have hf := storage_extendedDim_le_success A x s (finiteMass F)
    (hsub ⟨Q,hQ,F,hF,rfl⟩) hs (finiteState_ordinary_mass_success F s x hg)
  have hfinite : extendedDim false A x ≠ ⊤ :=
    ne_of_lt (hf.trans_lt (by simp))
  have hlow : ENNReal.ofReal (fsDim false x) ≤ extendedDim false A x := by
    unfold extendedDim
    apply le_sInf
    intro v hv
    obtain ⟨u,μ,hμ,_,hu,rfl⟩ := hv
    obtain ⟨G,rfl,hG⟩ := hclass μ hμ
    exact ENNReal.ofReal_le_ofReal
      (finiteTurns_fsDim_le G x u false (hG x) hu)
  have H := ENNReal.toReal_mono hfinite hlow
  have hn : 0 ≤ fsDim false x := finiteStateDimension_nonneg fairLaw x
  simpa only [dimension,ENNReal.toReal_ofReal hn] using H

/-- The best constant is one, witnessed on a binary normal tape
and attained by the pointwise dimension equality. -/
theorem finiteTurns_bestConstant (A : Set Mass)
    (hsub : fsMasses ⊆ A)
    (hclass : ∀ μ ∈ A, ∃ G : PushdownGambler,
      μ = G.wordMass ∧ ∀ x, finiteTurns G.toPushdown x) :
    bestConstant A = 1 := by
  let S : Set ℝ := {a | 0 ≤ a ∧
    ∀ x : Tape, a * fsDim false x ≤ dimension false A x}
  change sSup S = 1
  have hdim (x : Tape) := finiteTurns_class_dimension A hsub hclass x
  have hmem : (1 : ℝ) ∈ S := by
    refine ⟨zero_le_one,?_⟩
    intro x
    rw [one_mul,hdim]
  obtain ⟨x,_,hx⟩ := exists_normal_fsDimension_one
  have hbound : ∀ a ∈ S, a ≤ (1 : ℝ) := by
    intro a ha
    have H := ha.2 x
    rw [hdim,hx,mul_one] at H
    exact H
  exact le_antisymm (csSup_le ⟨1,hmem⟩ hbound)
    (le_csSup ⟨1,hbound⟩ hmem)

/-- Finite-turn stacks give neither a smaller tape-wise success
exponent nor a class-level constant below one. -/
theorem finiteTurn : finiteTurnStatement := by
  constructor
  · intro G x s strong hfinite hsuccess
    exact finiteTurns_fsDim_le G x s strong hfinite hsuccess
  · intro A hsub hclass
    exact finiteTurns_bestConstant A hsub hclass

end

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.successful_mass_eq_topWagers
#print axioms Agafonov.Algthermo.Storage.wagerControlGambler_wager
#print axioms Agafonov.Algthermo.Storage.wagerControlGambler_rational
#print axioms Agafonov.Algthermo.Storage.finiteMass_tape_succ
#print axioms Agafonov.Algthermo.Storage.finiteTurns_exists_finiteMass
#print axioms Agafonov.Algthermo.Storage.fsDim_le_of_finiteMass_success
#print axioms Agafonov.Algthermo.Storage.finiteTurns_fsDim_le
#print axioms Agafonov.Algthermo.Storage.storage_dimension_le_fsDim
#print axioms Agafonov.Algthermo.Storage.finiteTurns_class_dimension
#print axioms Agafonov.Algthermo.Storage.finiteTurns_bestConstant
#print axioms Agafonov.Algthermo.Storage.finiteTurn
