module
public import Agafonov.Algthermo.CounterSelection
public import Agafonov.Algthermo.MirrorDimensionAssembly
@[expose] public section

/-! Positive lower density transfers finite-state success of the selected
tape to physical pushdown input ranks. The only construction-specific
premise is the timed product mass identity.

Theorem 8.2.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov.Algthermo.Storage Agafonov.Algthermo Agafonov
open Filter
open scoped BigOperators Classical

noncomputable section

private theorem pushdownSelectionFair_full : fairLaw.FullSupport := by
  intro a
  change (0 : ℝ)<(2 : ℝ)⁻¹
  positivity

/-- The fair one-cell pushdown bounds unrestricted pushdown dimension. -/
theorem pushdownSelection_pdDim_le_one (τ : Timing) (x : Tape) :
    pdDim τ false false x ≤ 1 := by
  apply le_of_forall_gt
  intro t ht
  obtain ⟨u, hu, hut⟩ := exists_between ht
  have hm : (fairPushdownGambler τ).wordMass ∈ pdMasses τ false :=
    ⟨fairPushdownGambler τ, fairPushdown_inClass τ false, rfl⟩
  exact (pdDim_le_of_pdMass_success x τ false false _ u hm
    (zero_le_one.trans hu.le) (fairPushdown_success τ x u hu false)).trans_lt hut

private theorem pushdownSelectionRate_nonneg (keep : Word → Bool) (x : Tape) (n : ℕ) :
    0≤((selectedWord keep (prefixList x n)).length : ℝ)/(n : ℝ) :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private theorem pushdownSelectionDensity_eventually_gt (keep : Word → Bool) (x : Tape)
    (δ : ℝ) (hδ : δ<selectionDensity keep x) :
    ∀ᶠ n : ℕ in atTop,δ<((selectedWord keep (prefixList x n)).length : ℝ)/(n : ℝ) := by
  let f (n : ℕ) := ((selectedWord keep (prefixList x n)).length : ℝ)/(n : ℝ)
  have hlo : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of ⟨0,pushdownSelectionRate_nonneg keep x⟩
  exact eventually_lt_of_lt_liminf hδ hlo

private theorem pushdownSelectionStorageGale {Q : Type}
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

/-- A timed pushdown product with the rational finite-state wagering machine
preserves its output-word mass, with a factor one half on every omitted bit. -/
def SelectionProductMass : Prop :=
  ∀ (P : PushdownSelector) (Q : Type) (_ : Fintype Q)
    (F : WeightedGambler fairLaw Q) (W : Q → Wager) (x : Tape),
    (∀ n, P.toPushdown.control.Defined P.timing (prefixList x n)) →
    (∀ q a, ((W q).weight a : ℝ) = F.wager q a) →
    ∃ G : PushdownGambler, G.InClass P.timing false ∧
      ∀ n, G.wordMass (prefixList x n) =
        (1/2 : ℝ)^(n - (selectedWord P.decision (prefixList x n)).length) *
          finiteMass F (selectedWord P.decision (prefixList x n))

/-- A successful selected-word gambler is successful on the original
tape at the exponent corresponding to any positive strict lower
bound on the selection density. -/
theorem pushdownSelectionGambler_succeeds {Q : Type}
    (P : PushdownSelector) (F : WeightedGambler fairLaw Q)
    (G : PushdownGambler) (x z : Tape)
    (hMass : ∀ n, G.wordMass (prefixList x n) =
      (1/2 : ℝ)^(n - (selectedWord P.decision (prefixList x n)).length) *
        finiteMass F (selectedWord P.decision (prefixList x n)))
    (hsel : selects P.decision x z)
    (s δ : ℝ) (hsone : s≤1) (hδ : 0<δ)
    (hδd : δ<selectionDensity P.decision x) (hwin : F.GaleSucceeds s z) :
    succeeds false G.wordMass (1-(1-s)*δ) x := by
  let a (n : ℕ) := (selectedWord P.decision (prefixList x n)).length
  let t := 1-(1-s)*δ
  change Multihead.Success (gale G.wordMass t) x
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (pushdownSelectionDensity_eventually_gt P.decision x δ hδd)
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
    have H := hMass n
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
      rw [← pushdownSelectionStorageGale]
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
theorem pushdownSelection_success_bound {Q : Type} [Fintype Q]
    (hproduct : SelectionProductMass)
    (P : PushdownSelector) (F : WeightedGambler fairLaw Q)
    (x z : Tape)
    (hd : ∀ n,P.toPushdown.control.Defined P.timing (prefixList x n))
    (hsel : selects P.decision x z) (hpos : 0<selectionDensity P.decision x)
    (s : ℝ) (hs : 0≤s) (hsone : s≤1) (hF : F.RationalWagers)
    (hwin : F.GaleSucceeds s z) :
    pdDim P.timing false false x≤1-(1-s)*selectionDensity P.decision x := by
  let d := selectionDensity P.decision x
  have hdle : d≤1 := selectionDensity_le_one _ _
  change pdDim P.timing false false x≤1-(1-s)*d
  by_cases hsame : s=1
  · rw [hsame,sub_self,zero_mul,sub_zero]
    exact pushdownSelection_pdDim_le_one P.timing x
  · have hgap : 0<1-s := sub_pos.mpr (lt_of_le_of_ne hsone hsame)
    obtain ⟨β,hβ,hsum,hfactor⟩ := hF.exists_betting_distribution pushdownSelectionFair_full
    let W (q : Q) : Wager := ⟨β q,hβ q,hsum q⟩
    have hW (q : Q) (a : Bit) : ((W q).weight a : ℝ)=F.wager q a := by
      change (β q a : ℝ)=F.wager q a
      symm
      unfold WeightedGambler.wager
      rw [hfactor,mul_comm (fairLaw.prob a),div_mul_cancel₀ _ (pushdownSelectionFair_full a).ne']
    obtain ⟨G,hGclass,hGmass⟩ := hproduct P Q inferInstance F W x hd hW
    have hGmem : G.wordMass ∈ pdMasses P.timing false := ⟨G,hGclass,rfl⟩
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
    have hG := pushdownSelectionGambler_succeeds P F G x z hGmass hsel
      s δ hsone hδpos hδd hwin
    exact (pdDim_le_of_pdMass_success x P.timing false false G.wordMass
      (1-(1-s)*δ) hGmem htnon hG).trans_lt htstrict

/-- Positive-density pushdown selection follows from exact mass preservation
by the timed product. The second and third inequalities use the half barrier. -/
theorem pushdownSelection_of_productMass (hproduct : SelectionProductMass) :
    pushdownSelectionStatement := by
  intro P x z hd hsel d hpos
  have hdim : (pdDim P.timing false false x-(1-d))/d≤fsDim false z := by
    change (pdDim P.timing false false x-(1-d))/d≤sInf (finiteStateSuccessExponents fairLaw z)
    apply le_csInf (finiteStateSuccessExponents_nonempty
      (by decide : 2≤2) fairLaw pushdownSelectionFair_full z)
    intro s hs
    obtain ⟨hs,Q,hQ,F,hF,hwin⟩ := hs
    let : Fintype Q := hQ
    apply (div_le_iff₀ hpos).mpr
    by_cases h : s≤1
    · have H := pushdownSelection_success_bound hproduct P F x z hd hsel hpos
        s hs h hF hwin
      calc
        pdDim P.timing false false x-(1-d)≤(1-(1-s)*d)-(1-d) :=
          sub_le_sub_right H _
        _=s*d := by ring
    · calc
        pdDim P.timing false false x-(1-d)≤1-(1-d) :=
          sub_le_sub_right (pushdownSelection_pdDim_le_one P.timing x) _
        _=1*d := by ring
        _≤s*d := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge h)) hpos.le
  have hb := halfBarrier_holds.2 x P.timing false false
  have hb' : fsDim false x / 2 ≤ pdDim P.timing false false x := by
    linarith only [hb]
  refine ⟨hdim, div_le_div_of_nonneg_right (sub_le_sub_right hb' _) hpos.le, ?_⟩
  intro hx
  have hhalf := normal_mirror_lower x hx P.timing false
  calc
    1 - 1/(2*d) = (1/2-(1-d))/d := by
      field_simp [hpos.ne']; ring
    _ ≤ (pdDim P.timing false false x-(1-d))/d :=
      div_le_div_of_nonneg_right (sub_le_sub_right hhalf _) hpos.le
    _ ≤ fsDim false z := hdim

end
end Agafonov.Algthermo.Pushdown
