import Agafonov.Algthermo.AdaptiveTrialSchedule
import Agafonov.Algthermo.AdaptiveTrailerLookahead
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# Trial potentials and capital

The rational conditional bets preserve a node-mass potential until
the last letter of a trial. At that letter the potential is paid
into capital and the memory returns to its neutral value.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators Classical
noncomputable section

def trialBalance (b M i : ℕ) (matched : Bool) : ℚ :=
  (b : ℚ)^i * trialNodeMass b M (M-i) matched /
    trialNodeMass b M M true

theorem trialBalance_pos {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (i : ℕ) (f : Bool) : 0 < trialBalance b M i f := by
  have hp : (0 : ℚ) < b := by exact_mod_cast (show 0<b by omega)
  exact div_pos (mul_pos (pow_pos hp _) (trialNodeMass_pos hb hM _ _))
    (trialNodeMass_pos hb hM _ _)

theorem trialBalance_root {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M) :
    trialBalance b M 0 true = 1 := by
  unfold trialBalance
  rw [pow_zero,one_mul,Nat.sub_zero]
  exact div_self (trialNodeMass_pos hb hM _ _).ne'

/-- A nonexceptional complete word earns a strict gain. -/
theorem trialBalance_good_gt_one {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M) :
    1 < trialBalance b M M false := by
  have hd : (0 : ℚ) < (b : ℚ)^M := by
    apply pow_pos
    exact_mod_cast (show 0<b by omega)
  unfold trialBalance
  apply (one_lt_div (trialNodeMass_pos hb hM M true)).2
  rw [Nat.sub_self,trialNodeMass_leaf_mismatch,trialNodeMass_root]
  unfold trialGoodMass
  calc
    2*(b : ℚ)^M*((b : ℚ)^M-1) =
        (b : ℚ)^M * (2*(b : ℚ)^M-2) := by ring
    _ < (b : ℚ)^M*(2*(b : ℚ)^M-1) :=
      mul_lt_mul_of_pos_left
        (sub_lt_sub_left (by norm_num : (1 : ℚ)<2) _) hd

/-- The potential update is the exact normalized letter factor. -/
theorem trialBalance_step {b M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (i : ℕ) (hi : i < M) (f : Bool) (e a : Fin b) :
    trialBalance b M i f * ((b : ℚ)*trialLetterBet M (M-(i+1)) f e a) =
      trialBalance b M (i+1) (f && decide (a=e)) := by
  let u := trialNodeMass b M (M-i) f
  let v := trialNodeMass b M (M-(i+1)) (f && decide (a=e))
  let R := trialNodeMass b M M true
  have hu : u ≠ 0 := (trialNodeMass_pos hb hM _ _).ne'
  have hrem : M-(i+1)+1=M-i := by omega
  have hbet : trialLetterBet M (M-(i+1)) f e a = v/u := by
    unfold trialLetterBet
    rw [hrem]
  have hcancel : u*(v/u)=v := by
    rw [← mul_div_assoc,mul_comm u v,mul_div_cancel_right₀ _ hu]
  rw [hbet]
  change ((b : ℚ)^i*u/R)*((b : ℚ)*(v/u)) =
    (b : ℚ)^(i+1)*v/R
  calc
    _ = ((b : ℚ)^i*b)*(u*(v/u))/R := by ring
    _ = _ := by rw [hcancel,pow_succ]

def trialPotential (b : ℕ) {q M : ℕ} (p : TrialMemory q M) : ℚ :=
  match p with
  | none => 1
  | some r => trialBalance b M r.2.1.val r.2.2

theorem trialPotential_pos {b q M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (p : TrialMemory q M) : 0 < trialPotential b p := by
  cases p with
  | none => exact zero_lt_one
  | some r => exact trialBalance_pos hb hM _ _

theorem trialPotential_choose {b q M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (m : TrialMemory q M) (s : Fin q) (c : Bool) :
    trialPotential b (trialChoose hM m s c) = trialPotential b m := by
  cases m with
  | none =>
      cases c with
      | false => rfl
      | true => exact trialBalance_root hb hM
  | some r => rfl

def trialWager {b q M : ℕ} (W : Fin q → Fin M → Fin b)
    (p : TrialMemory q M) (a : Fin b) : ℚ :=
  match p with
  | none => (b : ℚ)⁻¹
  | some r => trialLetterBet M (M-(r.2.1.val+1)) r.2.2 (W r.1 r.2.1) a

theorem trialWager_pos {b q M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (p : TrialMemory q M) (a : Fin b) :
    0 < trialWager W p a := by
  cases p with
  | none =>
      apply inv_pos.mpr
      exact_mod_cast (show 0<b by omega)
  | some r => exact trialLetterBet_pos hb hM _ _ _ _

theorem trialWager_fair {b q M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (p : TrialMemory q M) :
    (∑ a : Fin b, trialWager W p a) = 1 := by
  cases p with
  | none =>
      change (∑ _ : Fin b, (b : ℚ)⁻¹)=1
      exact (uniformAdaptive hb 1).bet_sum 0
  | some r => exact trialLetterBet_fair hb hM _ _ _

def trialReward {b q M : ℕ} (W : Fin q → Fin M → Fin b)
    (p : TrialMemory q M) (a : Fin b) : ℚ :=
  if trialFinishes p then
    if trialFails W p a then trialBalance b M M true
    else trialBalance b M M false
  else 1

theorem trialReward_pos {b q M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (p : TrialMemory q M) (a : Fin b) :
    0 < trialReward W p a := by
  unfold trialReward
  split
  · split
    · exact trialBalance_pos hb hM _ _
    · exact trialBalance_pos hb hM _ _
  · exact zero_lt_one

theorem trialPotential_step {b q M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (p : TrialMemory q M) (a : Fin b) :
    trialPotential b p * ((b : ℚ)*trialWager W p a) =
      trialReward W p a * trialPotential b (trialAdvanceMemory W p a) := by
  cases p with
  | none =>
      have hbne : (b : ℚ) ≠ 0 := by
        exact_mod_cast (show b≠0 by omega)
      have hn : ¬ trialFinishes (none : TrialMemory q M) := by
        rintro ⟨r,hr,_⟩
        cases hr
      have hreward : trialReward W none a = 1 := if_neg hn
      change 1*((b : ℚ)*(b : ℚ)⁻¹) = trialReward W none a*1
      simp only [hreward,mul_inv_cancel₀ hbne,one_mul]
  | some r =>
      have hs := trialBalance_step hb hM r.2.1.val r.2.1.isLt
        r.2.2 (W r.1 r.2.1) a
      change trialBalance b M r.2.1.val r.2.2 *
        ((b : ℚ)*trialWager W (some r) a) =
        trialBalance b M (r.2.1.val+1) (trialMatch W r a) at hs
      change trialBalance b M r.2.1.val r.2.2 *
        ((b : ℚ)*trialWager W (some r) a) = _
      rw [hs]
      have hr := r.2.1.isLt
      by_cases h : r.2.1.val+1<M
      · have hne : r.2.1.val+1≠M := by omega
        have hfinish : ¬ trialFinishes (some r) := by
          rintro ⟨z,hz,hend⟩
          have hz' : r=z := Option.some.inj hz
          subst z
          exact hne hend
        have hadv : trialAdvanceMemory W (some r) a =
            some (r.1,⟨r.2.1.val+1,h⟩,trialMatch W r a) := by
          simp only [trialAdvanceMemory,dif_pos h]
        have hreward : trialReward W (some r) a=1 := if_neg hfinish
        simp only [hreward,hadv,one_mul,trialPotential]
      · have he : r.2.1.val+1=M := by omega
        have hfinish : trialFinishes (some r) := ⟨r,rfl,he⟩
        have hadv : trialAdvanceMemory W (some r) a=none := by
          simp only [trialAdvanceMemory,dif_neg h]
        have hreward : trialReward W (some r) a =
            trialBalance b M M (trialMatch W r a) := by
          unfold trialReward
          rw [if_pos hfinish]
          cases hf : trialMatch W r a with
          | false =>
              have hbad : ¬ trialFails W (some r) a := by
                rintro ⟨z,hz,_,hflag⟩
                have hz' : r=z := Option.some.inj hz
                subst z
                rw [hf] at hflag
                cases hflag
              exact if_neg hbad
          | true =>
              exact if_pos (show trialFails W (some r) a from ⟨r,rfl,he,hf⟩)
        rw [hreward,hadv]
        change trialBalance b M (r.2.1.val+1) (trialMatch W r a) =
          trialBalance b M M (trialMatch W r a)*1
        rw [he,mul_one]

/-- A positive potential on finite memory has a uniform positive
lower bound, independent of the input horizon. -/
theorem trialPotential_log_lower {b q M : ℕ} :
    ∃ A : ℝ, ∀ p : TrialMemory q M,
      A ≤ Real.log (trialPotential b p : ℝ) := by
  let f : TrialMemory q M → ℝ := fun p => Real.log (trialPotential b p : ℝ)
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ f
    ⟨none,Finset.mem_univ _⟩
  exact ⟨f p,fun r => hp r (Finset.mem_univ r)⟩

/-- The logarithmic potential identity pays the good-trial reward
at every completion and corrects it at exceptional completions. -/
theorem trialLog_step {b q M : ℕ} (hb : 2 ≤ b) (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (p : TrialMemory q M) (a : Fin b) :
    Real.log (((b : ℚ)*trialWager W p a : ℚ) : ℝ) +
      Real.log (trialPotential b p : ℝ) =
      (if trialFinishes p then Real.log (trialBalance b M M false : ℝ) else 0) +
      (if trialFails W p a then
        Real.log (trialBalance b M M true : ℝ) -
          Real.log (trialBalance b M M false : ℝ) else 0) +
      Real.log (trialPotential b (trialAdvanceMemory W p a) : ℝ) := by
  have hp : (0 : ℝ) < (trialPotential b p : ℝ) := by
    exact_mod_cast trialPotential_pos hb hM p
  have hw : (0 : ℝ) < (((b : ℚ)*trialWager W p a : ℚ) : ℝ) := by
    have hbq : (0 : ℚ) < b := by exact_mod_cast (show 0<b by omega)
    exact_mod_cast mul_pos hbq (trialWager_pos hb hM W p a)
  have hr : (0 : ℝ) < (trialReward W p a : ℝ) := by
    exact_mod_cast trialReward_pos hb hM W p a
  have hn : (0 : ℝ) <
      (trialPotential b (trialAdvanceMemory W p a) : ℝ) := by
    exact_mod_cast trialPotential_pos hb hM (trialAdvanceMemory W p a)
  have he : (trialPotential b p : ℝ) *
      (((b : ℚ)*trialWager W p a : ℚ) : ℝ) =
      (trialReward W p a : ℝ) *
        (trialPotential b (trialAdvanceMemory W p a) : ℝ) := by
    exact_mod_cast trialPotential_step hb hM W p a
  have hl := congrArg Real.log he
  rw [Real.log_mul hp.ne' hw.ne', Real.log_mul hr.ne' hn.ne'] at hl
  rw [add_comm (Real.log (trialPotential b p : ℝ))
    (Real.log (((b : ℚ)*trialWager W p a : ℚ) : ℝ))] at hl
  have hfail : trialFails W p a → trialFinishes p := by
    rintro ⟨r,hp',hf,_⟩
    exact ⟨r,hp',hf⟩
  by_cases hf : trialFinishes p
  · by_cases hbad : trialFails W p a
    · have H : trialReward W p a = trialBalance b M M true := by
        simp [trialReward,hf,hbad]
      rw [H] at hl
      rw [if_pos hf,if_pos hbad]
      calc
        _ = _ := hl
        _ = _ := by ring
    · have H : trialReward W p a = trialBalance b M M false := by
        simp [trialReward,hf,hbad]
      rw [H] at hl
      rw [if_pos hf,if_neg hbad,add_zero]
      exact hl
  · have hbad : ¬ trialFails W p a := fun h => hf (hfail h)
    have H : trialReward W p a = 1 := by simp [trialReward,hf]
    rw [H,Rat.cast_one,Real.log_one,zero_add] at hl
    rw [if_neg hf,if_neg hbad,zero_add,zero_add]
    exact hl

/-- Every finite history has positive capital when all rational
wagers of the adaptive gambler are strictly positive. -/
theorem adaptiveCapital_pos_of_bets {b k : ℕ} {Q : Type*} [Fintype Q]
    (hb : 2 ≤ b) (H : AdaptiveMultiheadGambler (Fin b) Q k)
    (hbet : ∀ q a, 0 < H.bet q a) (x : ℕ → Fin b) (n : ℕ) :
    0 < H.finiteNormalizedCapital (prefixList x n) := by
  induction n with
  | zero =>
      rw [prefix_zero,H.finiteNormalizedCapital_nil]
      exact zero_lt_one
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc',H.finiteNormalizedCapital_snoc]
      apply mul_pos ih
      unfold AdaptiveMultiheadGambler.factor
      rw [Fintype.card_fin]
      exact mul_pos (by exact_mod_cast (show 0<b by omega))
        (by exact_mod_cast hbet _ _)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.trialBalance_pos
#print axioms Agafonov.Algthermo.trialBalance_root
#print axioms Agafonov.Algthermo.trialBalance_good_gt_one
#print axioms Agafonov.Algthermo.trialBalance_step
#print axioms Agafonov.Algthermo.trialPotential_pos
#print axioms Agafonov.Algthermo.trialPotential_choose
#print axioms Agafonov.Algthermo.trialWager_pos
#print axioms Agafonov.Algthermo.trialWager_fair
#print axioms Agafonov.Algthermo.trialReward_pos
#print axioms Agafonov.Algthermo.trialPotential_step
#print axioms Agafonov.Algthermo.trialPotential_log_lower
#print axioms Agafonov.Algthermo.trialLog_step
#print axioms Agafonov.Algthermo.adaptiveCapital_pos_of_bets
