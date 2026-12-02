import Agafonov.Algthermo.CounterSelectionMass
import Agafonov.Algthermo.CounterDimension
import Agafonov.NormalityDimension
import Mathlib.Tactic.Ring

/-!
# Counter selection and finite-state dimension

Positive lower density transfers successful output bets to physical
input ranks. The bounded counter comparison gives the subsequence
dimension inequality and normality preservation.
-/

namespace Agafonov.Algthermo.Storage

open Filter
open scoped BigOperators Classical
noncomputable section

private theorem selectionFair_full : fairLaw.FullSupport := by
  intro a
  change (0 : ℝ)<(2 : ℝ)⁻¹
  positivity

private theorem selectionFsDim_le_one (x : Tape) : fsDim false x≤1 :=
  finiteStateDimension_le_one (by decide : 2≤2) fairLaw selectionFair_full x

private theorem selectionRate_nonneg (keep : Word → Bool) (x : Tape) (n : ℕ) :
    0≤((selectedWord keep (prefixList x n)).length : ℝ)/(n : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem selectionRate_le_one (keep : Word → Bool) (x : Tape) (n : ℕ) :
    ((selectedWord keep (prefixList x n)).length : ℝ)/(n : ℝ)≤1 := by
  by_cases hn : n=0
  · subst n
    simp
  · apply (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
    exact_mod_cast selectedWord_tape_length_le keep x n

theorem selectionDensity_le_one (keep : Word → Bool) (x : Tape) :
    selectionDensity keep x≤1 := by
  let f (n : ℕ) := ((selectedWord keep (prefixList x n)).length : ℝ)/(n : ℝ)
  have hlo : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of ⟨0,selectionRate_nonneg keep x⟩
  exact liminf_le_of_frequently_le
    (Eventually.of_forall (selectionRate_le_one keep x)).frequently hlo

private theorem selectionDensity_eventually_gt (keep : Word → Bool) (x : Tape)
    (δ : ℝ) (hδ : δ<selectionDensity keep x) :
    ∀ᶠ n : ℕ in atTop,δ<((selectedWord keep (prefixList x n)).length : ℝ)/(n : ℝ) := by
  let f (n : ℕ) := ((selectedWord keep (prefixList x n)).length : ℝ)/(n : ℝ)
  have hlo : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of ⟨0,selectionRate_nonneg keep x⟩
  exact eventually_lt_of_lt_liminf hδ hlo

private theorem selectionStorageGale {Q : Type}
    (F : WeightedGambler fairLaw Q) (s : ℝ) (w : Word) :
    gale (finiteMass F) s w = F.galeValue s F.start w := by
  symm
  have hmass : fairLaw.wordMass w=(2 : ℝ)^(-(w.length : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact LetterDistribution.uniform_wordMass 2 (by decide) w
  unfold WeightedGambler.galeValue gale finiteMass
  rw [hmass,← Real.rpow_mul (by norm_num : (0 : ℝ)≤2)]
  have he : -(w.length : ℝ)*(1-s)=s*(w.length : ℝ)+ -(w.length : ℝ) := by ring
  rw [he,Real.rpow_add (by norm_num : (0 : ℝ)<2)]
  ring

/-- A successful selected-word gambler is successful on the original
tape at the exponent corresponding to any positive strict lower
bound on the selection density. -/
theorem selectionGambler_succeeds {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (F : WeightedGambler fairLaw Q) (W : Q → Wager)
    {B : ℕ} (hB : P.toCounterMachine.control.Bounded B) (x z : Tape)
    (hd : ∀ n,P.toCounterMachine.control.Defined P.timing (prefixList x n))
    (hsel : selects P.decision x z)
    (hW : ∀ q a, ((W q).weight a : ℝ)=F.wager q a)
    (s δ : ℝ) (hsone : s≤1) (hδ : 0<δ)
    (hδd : δ<selectionDensity P.decision x) (hwin : F.GaleSucceeds s z) :
    succeeds false (selectionCounterGambler P F.start F.step W).wordMass
      (1-(1-s)*δ) x := by
  let G := selectionCounterGambler P F.start F.step W
  let a (n : ℕ) := (selectedWord P.decision (prefixList x n)).length
  let t := 1-(1-s)*δ
  change Multihead.Success (gale G.wordMass t) x
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (selectionDensity_eventually_gt P.decision x δ hδd)
  intro L
  obtain ⟨j,hj,hF⟩ := hwin L (max N 1)
  obtain ⟨n,hn⟩ := selectedWord_tape_length_surjective P.decision x
    (hδ.trans hδd) j
  change a n=j at hn
  have hjn : j≤n := by
    rw [← hn]
    exact selectedWord_tape_length_le _ _ _
  have hNn : N≤n := (le_max_left N 1).trans (hj.trans hjn)
  have hnpos : (0 : ℝ)<n := Nat.cast_pos.mpr
    (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans (hj.trans hjn)))
  have hrate := hN n hNn
  change δ<(a n : ℝ)/(n : ℝ) at hrate
  rw [hn] at hrate
  have hcount : δ*(n : ℝ)≤(j : ℝ) := ((lt_div_iff₀ hnpos).mp hrate).le
  have hword : selectedWord P.decision (prefixList x n)=prefixList z j := by
    have H := hsel n
    change selectedWord P.decision (prefixList x n)=prefixList z (a n) at H
    rw [hn] at H
    exact H
  have hmass : G.wordMass (prefixList x n)=(1/2 : ℝ)^(n-j)*finiteMass F (prefixList z j) := by
    have H := selectionGambler_mass_eq P F W hB x hd hW n
    change G.wordMass (prefixList x n)=(1/2 : ℝ)^(n-a n)*
      finiteMass F (selectedWord P.decision (prefixList x n)) at H
    rw [hn,hword] at H
    exact H
  have hpow : (2 : ℝ)^(t*(n : ℝ))*(1/2 : ℝ)^(n-j)=
      (2 : ℝ)^(t*(n : ℝ)-((n-j : ℕ) : ℝ)) := by
    have he : (1/2 : ℝ)^(n-j)=(2 : ℝ)^(-((n-j : ℕ) : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ)≤2),Real.rpow_natCast,one_div,inv_pow]
    rw [he,← Real.rpow_add (by norm_num : (0 : ℝ)<2),sub_eq_add_neg]
  have hexp : s*(j : ℝ)≤t*(n : ℝ)-((n-j : ℕ) : ℝ) := by
    rw [Nat.cast_sub hjn]
    calc
      _ = (j : ℝ)-(1-s)*(j : ℝ) := by ring
      _ ≤ (j : ℝ)-(1-s)*(δ*(n : ℝ)) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left hcount (sub_nonneg.mpr hsone)) _
      _ = _ := by dsimp only [t]; ring
  have hmassnon : 0≤finiteMass F (prefixList z j) :=
    mul_nonneg (fairLaw.wordMass_nonneg _) (F.capital_nonneg _ _)
  refine ⟨n,?_⟩
  calc
    L≤F.galeValue s F.start (prefixList z j) := hF.le
    _ = (2 : ℝ)^(s*(j : ℝ))*finiteMass F (prefixList z j) := by
      rw [← selectionStorageGale]
      unfold gale
      rw [prefix_length]
    _ ≤ (2 : ℝ)^(t*(n : ℝ)-((n-j : ℕ) : ℝ))*finiteMass F (prefixList z j) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) hmassnon
    _ = gale G.wordMass t (prefixList x n) := by
      unfold gale
      rw [prefix_length,hmass,← mul_assoc,hpow]

/-- Every nonnegative rational finite-state success exponent at most
one on the selected tape gives the corresponding dimension bound
at the actual lower selection density. -/
theorem counterSelection_success_bound {m : ℕ} {Q : Type} [Fintype Q]
    (P : CounterSelector m) (F : WeightedGambler fairLaw Q)
    {B : ℕ} (hB : P.toCounterMachine.control.Bounded B) (x z : Tape)
    (hd : ∀ n,P.toCounterMachine.control.Defined P.timing (prefixList x n))
    (hsel : selects P.decision x z) (hpos : 0<selectionDensity P.decision x)
    (s : ℝ) (hs : 0≤s) (hsone : s≤1) (hF : F.RationalWagers)
    (hwin : F.GaleSucceeds s z) :
    fsDim false x≤1-(1-s)*selectionDensity P.decision x := by
  let d := selectionDensity P.decision x
  have hdle : d≤1 := selectionDensity_le_one _ _
  change fsDim false x≤1-(1-s)*d
  by_cases hsame : s=1
  · rw [hsame,sub_self,zero_mul,sub_zero]
    exact selectionFsDim_le_one x
  · have hgap : 0<1-s := sub_pos.mpr (lt_of_le_of_ne hsone hsame)
    obtain ⟨β,hβ,hsum,hfactor⟩ := hF.exists_betting_distribution selectionFair_full
    let W (q : Q) : Wager := ⟨β q,hβ q,hsum q⟩
    have hW (q : Q) (a : Bit) : ((W q).weight a : ℝ)=F.wager q a := by
      change (β q a : ℝ)=F.wager q a
      symm
      unfold WeightedGambler.wager
      rw [hfactor,mul_comm (fairLaw.prob a),div_mul_cancel₀ _ (selectionFair_full a).ne']
    let G := selectionCounterGambler P F.start F.step W
    have hGb : G.toCounterMachine.control.Bounded B :=
      selectionGambler_bounded P F.start F.step W hB
    apply le_of_forall_gt
    intro t ht
    have hthreshold : (1-t)/(1-s)<d := by
      apply (div_lt_iff₀ hgap).mpr
      calc
        1-t<1-(1-(1-s)*d) := sub_lt_sub_left ht 1
        _=d*(1-s) := by ring
    obtain ⟨δ,hδ,hδd⟩ := exists_between (max_lt hpos hthreshold)
    have hδpos : 0<δ := (le_max_left _ _).trans_lt hδ
    have hδle : δ≤1 := hδd.le.trans hdle
    have htnon : 0≤1-(1-s)*δ := by
      apply sub_nonneg.mpr
      calc
        (1-s)*δ≤1*δ :=
          mul_le_mul_of_nonneg_right (sub_le_self _ hs) hδpos.le
        _≤1 := by rw [one_mul]; exact hδle
    have htstrict : 1-(1-s)*δ<t := by
      have H := (div_lt_iff₀ hgap).mp ((le_max_right _ _).trans_lt hδ)
      calc
        1-(1-s)*δ<1-(1-t) := sub_lt_sub_left
          (by simpa only [mul_comm (1-s) δ] using H) 1
        _=t := by ring
    have hG := selectionGambler_succeeds P F W hB x z hd hsel hW
      s δ hsone hδpos hδd hwin
    exact (counterSuccess_fsDim_le G B hGb x (1-(1-s)*δ) false htnon hG).trans_lt htstrict

/-- Positive-density selection by a uniformly bounded counter
controller satisfies the dimension inequality in the frozen model. -/
theorem counterSelection : counterSelectionStatement := by
  intro m P x z hB hd hsel d hpos
  obtain ⟨B,hB⟩ := hB
  have hdim : (fsDim false x-(1-d))/d≤fsDim false z := by
    change (fsDim false x-(1-d))/d≤sInf (finiteStateSuccessExponents fairLaw z)
    apply le_csInf (finiteStateSuccessExponents_nonempty
      (by decide : 2≤2) fairLaw selectionFair_full z)
    intro s hs
    obtain ⟨hs,Q,hQ,F,hF,hwin⟩ := hs
    letI : Fintype Q := hQ
    apply (div_le_iff₀ hpos).mpr
    by_cases h : s≤1
    · have H := counterSelection_success_bound P F hB x z hd hsel hpos s hs h hF hwin
      calc
        fsDim false x-(1-d)≤(1-(1-s)*d)-(1-d) :=
          sub_le_sub_right H _
        _=s*d := by ring
    · calc
        fsDim false x-(1-d)≤1-(1-d) :=
          sub_le_sub_right (selectionFsDim_le_one x) _
        _=1*d := by ring
        _≤s*d := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge h)) hpos.le
  refine ⟨hdim,?_⟩
  intro hx
  have hX : fsDim false x=1 := (finiteStateDimension_binary_eq_one_iff_normal x).mpr hx
  have hlow : 1≤fsDim false z := by
    rw [hX,show 1-(1-d)=d by ring,div_self hpos.ne'] at hdim
    exact hdim
  exact (finiteStateDimension_binary_eq_one_iff_normal z).mp
    (le_antisymm (selectionFsDim_le_one z) hlow)

end
end Agafonov.Algthermo.Storage

#check (Agafonov.Algthermo.Storage.counterSelection : Agafonov.Algthermo.Storage.counterSelectionStatement)
#print axioms Agafonov.Algthermo.Storage.selectionDensity_le_one
#print axioms Agafonov.Algthermo.Storage.selectionGambler_succeeds
#print axioms Agafonov.Algthermo.Storage.counterSelection_success_bound
#print axioms Agafonov.Algthermo.Storage.counterSelection
