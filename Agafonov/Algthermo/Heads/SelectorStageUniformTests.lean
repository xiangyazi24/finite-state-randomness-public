module
public import Agafonov.Algthermo.Heads.SelectorStageEnvelopes
public import Agafonov.Algthermo.Heads.SelectorStageBlockBudget
@[expose] public section

/-!
# Almost-sure uniform physical stage tests

The input construction of *Selection-based multi-head
Kamae–Weiss* (§3.14.15) uses simultaneous finite-interface tests.
The constants of the paired-clock and raw-window laws depend
only on the reached class. The threshold exponent may also
depend on the size of the tested gambler.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead MeasureTheory Filter Topology
open scoped Classical ENNReal

noncomputable section

/-- The uniform good event consists of all four stage tests,
on the original physical raw sample space. -/
def selectorPhysicalStageGood {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (D : Finset ((Fin q × Fin 2) × Bool))
    (b M P j B C₀ D₀ e : ℕ) (A δ δ' : ℝ) (u : List (Fin 2))
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (raw : ℕ → Fin 2) : Prop :=
  let K := b^2
  let W := corridorStageWidth K (j+1)
  let H := corridorStageStart K (j+1)+W
  let O := corridorStageStart K (j+2)
  let L := selectorPhysicalStageLength j
  let w := selectorPhysicalSourceWidth D₀ j+L
  let d := selectorPhysicalStageStride j*B
  let radius := selectorPhysicalStageRadius C₀ b j
  let κ := ((4*w : ℕ) : ℝ)*(A/Real.sqrt ((selectorPhysicalStageStride j : ℝ)+1))
  let τ := selectorPhysicalStageExponent b e j
  let T := (2 : ℝ)^τ
  let tape := selectorGatedTape R K M P u
  raw ∉ (⋃ θ : SelectorFreshInterface q H, selectorFreshInterfaceBad R C H L δ' tape θ) ∧
  raw ∉ (⋃ θ : SelectorPairInterface R D H,
    selectorPairInterfaceBad R D H W d (4*w) radius L κ τ δ tape θ) ∧
  raw ∉ (⋃ θ : SelectorNoncontactInterface q r k H, selectorNoncontactInterfaceBad R K M P j u H G T θ) ∧
  raw ∉ {raw | ∃ t L : ℕ, ∃ g : Fin r, ∃ p : Fin k → ℕ,
    u.length ≤ t ∧ t+L ≤ O ∧ (∀ i, p i ≤ O) ∧
    (let y := tape raw;
      (∀ i < L, y (t+i) = raw (t+i)) ∧
      T ≤ (blockTrace G (prefixList y t) g p (prefixList (fun i => y (t+i)) L)).factors.prod)}

private theorem selectorStage_envelope_pow (z c e f : ℕ) (hz : 1 ≤ z) (hef : e ≤ f) :
    c*z^e ≤ c*z^f := Nat.mul_le_mul_left c (pow_le_pow_right₀ hz hef)

private theorem selectorNatENNReal_mono (a b : ℕ) (h : a ≤ b) :
    (a : ℝ≥0∞) ≤ (b : ℝ≥0∞) := by exact_mod_cast h

/-- The paired, fresh-window and two capital tests all hold
eventually almost surely with classwise constants independent
of the sparse period, the sampled tape, and the tested gambler. -/
theorem selectorPhysicalStageGood_ae {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (D : Finset ((Fin q × Fin 2) × Bool))
    (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (hproj : D.image Prod.fst = C) (hret : ∀ p : Bool, ∃ t ∈ D, R.accepts t.1.1 = true ∧ t.2 = p)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true) (v w : List (Fin 2 × Fin 2))
    (hv : v.foldl (freeSelectorStep R) z = z) (hw : w.foldl (freeSelectorStep R) z = z)
    (hneq : selectorFreeCount R z v*w.length ≠ selectorFreeCount R z w*v.length) :
    ∃ B C₀ D₀ : ℕ, ∃ A δ δ' : ℝ, 0 < B ∧ 0 < C₀ ∧ 0 < D₀ ∧ 0 < A ∧ 0 < δ ∧ 0 < δ' ∧
      4 ≤ δ'*D₀ ∧
      ∀ (b M P : ℕ), 2 ≤ b → 0 < M → 4*M ≤ b^2 → ∀ (u : List (Fin 2))
        (r k : ℕ) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k),
        ∀ᵐ raw ∂(fairRootLaw ℕ), ∀ᶠ j : ℕ in atTop,
          selectorPhysicalStageGood R C D b M P j B C₀ D₀ (2*(k+20)) A δ δ' u G raw := by
  obtain ⟨B,H₀,n₀,A,δ,γ,v₀,m₀,B',hB,hA,hδ,hγ,hv₀,hm₀,hB',hpair⟩ :=
    selectorPairInterfaceBad_class_bound R C hC D hD hproj hret z hz hk v w hv hw hneq
  obtain ⟨δ',γ',hδ',hγ',n₁,hfresh⟩ := selectorFreshInterfaceBad_class_bound R C hC z hz hk
  obtain ⟨C₀,hC₀⟩ := exists_nat_gt (2*(1+2*m₀)/v₀)
  obtain ⟨D₀,hD₀⟩ := exists_nat_gt (4/δ')
  have hCp : 0 < C₀ := Nat.cast_pos.mp ((by positivity : 0 < 2*(1+2*m₀)/v₀).trans hC₀)
  have hDp : 0 < D₀ := Nat.cast_pos.mp ((by positivity : 0 < 4/δ').trans hD₀)
  have hD₀' : 4 ≤ δ'*(D₀ : ℝ) := by
    have h := (div_lt_iff₀ hδ').mp hD₀
    linarith
  refine ⟨B,C₀,D₀,A,δ,δ',hB,hCp,hDp,hA,hδ,hδ',hD₀',?_⟩
  intro b M P hb hM hK u r k G
  let K := b^2
  let e := 2*(k+20)
  let root := selectorPhysicalStageRoot b
  let W (j : ℕ) := corridorStageWidth K (j+1)
  let H (j : ℕ) := corridorStageStart K (j+1)+W j
  let O (j : ℕ) := corridorStageStart K (j+2)
  let L := selectorPhysicalStageLength
  let width (j : ℕ) := 4*(selectorPhysicalSourceWidth D₀ j+L j)
  let stride (j : ℕ) := selectorPhysicalStageStride j*B
  let radius := selectorPhysicalStageRadius C₀ b
  let κ (j : ℕ) := (width j : ℝ)*(A/Real.sqrt ((selectorPhysicalStageStride j : ℝ)+1))
  let τ := selectorPhysicalStageExponent b e
  let T (j : ℕ) := (2 : ℝ)^τ j
  let tape := selectorGatedTape R K M P u
  let E₀ (j : ℕ) := ⋃ θ : SelectorFreshInterface q (H j), selectorFreshInterfaceBad R C (H j) (L j) δ' tape θ
  let E₁ (j : ℕ) := ⋃ θ : SelectorPairInterface R D (H j),
    selectorPairInterfaceBad R D (H j) (W j) (stride j) (width j) (radius j) (L j) (κ j) (τ j) δ tape θ
  let E₂ (j : ℕ) := ⋃ θ : SelectorNoncontactInterface q r k (H j),
    selectorNoncontactInterfaceBad R K M P j u (H j) G (T j) θ
  let E₃ (j : ℕ) : Set (ℕ → Fin 2) := {raw | ∃ a n : ℕ, ∃ g : Fin r, ∃ p : Fin k → ℕ,
    u.length ≤ a ∧ a+n ≤ O j ∧ (∀ i, p i ≤ O j) ∧
    (let y := tape raw;
      (∀ i < n, y (a+i) = raw (a+i)) ∧
      T j ≤ (blockTrace G (prefixList y a) g p (prefixList (fun i => y (a+i)) n)).factors.prod)}
  have hlarge := selectorStage_eventually_large b u.length H₀ (max n₀ n₁) hb
  have henv (j : ℕ) := selectorStage_envelopes b B C₀ j hb
  have hroot (j : ℕ) : 1 ≤ root j := (by omega : 1 ≤ j+1).trans (selectorStageIndex_le_root b j hb)
  have hτ (j : ℕ) : 0 ≤ τ j := by
    unfold τ selectorPhysicalStageExponent
    have hbl : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hT (j : ℕ) : 0 < T j := Real.rpow_pos_of_pos (by norm_num) _
  have hrecip (j : ℕ) : 1/T j = (2 : ℝ)^(-τ j) := by
    dsimp only [T]
    rw [one_div,Real.rpow_neg (by positivity)]
  have hW (j : ℕ) : W j = root j^2 := selectorPhysicalStageWidth_eq b j
  have hae₀ : ∀ᵐ raw ∂(fairRootLaw ℕ), ∀ᶠ j in atTop, raw ∉ E₀ j := by
    apply selectorStage_expQuad_ae b 6 hb γ' hγ' (q*2*(b^2+3)^3)
    filter_upwards [hlarge] with j hj
    have H' := hfresh (H j) (L j) ((le_max_right _ _).trans hj.2.2.1) tape
    apply H'.trans
    have h : q*2*(H j+1)^3 ≤ (q*2*(b^2+3)^3)*(root j)^6 := by
      have hu : H j+1 ≤ (b^2+3)*(root j)^2 := (Nat.le_succ _).trans (henv j).1
      calc
        _ ≤ q*2*((b^2+3)*(root j)^2)^3 := by gcongr
        _ = _ := by rw [mul_pow,← pow_mul]; ring
    have hc : (q : ℝ≥0∞)*2*((H j+1 : ℕ) : ℝ≥0∞)^3 ≤
        ((q*2*(b^2+3)^3 : ℕ) : ℝ≥0∞)*(root j : ℝ≥0∞)^6 := by
      have Hc := selectorNatENNReal_mono _ _ h
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using Hc
    have hLcast : (L j : ℝ) = ((j : ℝ)+1)^2 := by
      unfold L selectorPhysicalStageLength
      push_cast
      rfl
    rw [hLcast]
    exact mul_le_mul_left hc _
  have hae₂ : ∀ᵐ raw ∂(fairRootLaw ℕ), ∀ᶠ j in atTop, raw ∉ E₂ j := by
    apply selectorStage_threshold_ae b e hb (q^3*r*(b^2+3)^(k+14))
    filter_upwards [hlarge] with j hj
    have H' := selectorNoncontactInterfaceBad_bound R K M P j hM hK u hj.1 (H j) G (T j) (hT j)
    apply H'.trans
    rw [hrecip]
    have he : 2*(k+14) ≤ e := by dsimp [e]; omega
    have h : q^3*r*(H j+2)^(k+14) ≤ (q^3*r*(b^2+3)^(k+14))*(root j)^e := by
      calc
        _ ≤ q^3*r*((b^2+3)*(root j)^2)^(k+14) := by gcongr; exact (henv j).1
        _ = (q^3*r*(b^2+3)^(k+14))*(root j)^(2*(k+14)) := by rw [mul_pow,← pow_mul]; ring
        _ ≤ _ := selectorStage_envelope_pow _ _ _ _ (hroot j) he
    have hc : ((q : ℝ≥0∞)^3*(r : ℝ≥0∞))*((H j+2 : ℕ) : ℝ≥0∞)^(k+14) ≤
        ((q^3*r*(b^2+3)^(k+14) : ℕ) : ℝ≥0∞)*(root j : ℝ≥0∞)^e := by
      have Hc := selectorNatENNReal_mono _ _ h
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using Hc
    exact mul_le_mul_left hc _
  have hae₃ : ∀ᵐ raw ∂(fairRootLaw ℕ), ∀ᶠ j in atTop, raw ∉ E₃ j := by
    apply selectorStage_threshold_ae b e hb (r*(b^4+1)^(k+2))
    apply Filter.Eventually.of_forall
    intro j
    have H' := selectorGatedTape_freshBlock_uniform_tail R K M P u (O j) G (T j) (hT j)
    apply H'.trans
    rw [hrecip]
    have he : 2*(k+2) ≤ e := by dsimp [e]; omega
    have h : r*(O j+1)^(k+2) ≤ (r*(b^4+1)^(k+2))*(root j)^e := by
      calc
        _ ≤ r*((b^4+1)*(root j)^2)^(k+2) := by gcongr; exact (henv j).2.1
        _ = (r*(b^4+1)^(k+2))*(root j)^(2*(k+2)) := by rw [mul_pow,← pow_mul]; ring
        _ ≤ _ := selectorStage_envelope_pow _ _ _ _ (hroot j) he
    have hc : (r : ℝ≥0∞)*((O j+1 : ℕ) : ℝ≥0∞)^(k+2) ≤
        ((r*(b^4+1)^(k+2) : ℕ) : ℝ≥0∞)*(root j : ℝ≥0∞)^e := by
      have Hc := selectorNatENNReal_mono _ _ h
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using Hc
    exact mul_le_mul_left hc _
  -- All three terms of the paired estimate share one exponential interface envelope.
  let c := Fintype.card (SelectorClockPair R D)
  let c₀ := c*(b^2+3)^9*(2*C₀+1)*B
  let c₁ := c*(b^2+3)^7*8
  let c₂ := c*(b^2+3)^7
  let cmax := c₀+c₁+c₂
  have hae₁ : ∀ᵐ raw ∂(fairRootLaw ℕ), ∀ᶠ j in atTop, raw ∉ E₁ j := by
    apply selectorStage_threeTails_ae b e hb (1/(2*B'^2)) γ (by positivity) hγ cmax
    filter_upwards [hlarge] with j hj
    let V : ℝ := ((j : ℝ)+1)*(root j : ℝ)
    have hrootPos : 0 < root j := Nat.zero_lt_one.trans_le (hroot j)
    have hrootReal : 0 < (root j : ℝ) := Nat.cast_pos.mpr hrootPos
    have hV : 0 < V := by
      unfold V
      exact mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) j]) hrootReal
    have hV₁ : 1 ≤ V := by
      unfold V
      exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by exact_mod_cast hroot j)
    have hRad : 2*(V+2*m₀)/v₀ ≤ (radius j : ℝ) := by
      have hc := (div_lt_iff₀ hv₀).mp hC₀
      have hp := mul_le_mul_of_nonneg_right hc.le hV.le
      have hm := mul_nonneg hm₀ (sub_nonneg.mpr hV₁)
      apply (div_le_iff₀ hv₀).2
      unfold radius selectorPhysicalStageRadius
      push_cast
      dsimp only [V] at hp hm ⊢
      nlinarith only [hp,hm]
    have H' := hpair (H j) (W j) (selectorPhysicalStageStride j) (width j) (radius j) (L j)
      hj.2.1 (by rw [hW]; exact pow_pos hrootPos 2) (by unfold selectorPhysicalStageStride; positivity)
      ((le_max_left _ _).trans hj.2.2.1) (τ j) V (hτ j) hV hRad tape
    apply H'.trans
    dsimp only at H'
    have hr : V^2/(2*(W j : ℝ)*B'^2) = (1/(2*B'^2))*((j : ℝ)+1)^2 := by
      unfold V
      rw [hW]
      push_cast
      field_simp [hrootReal.ne',hB'.ne']
    have hL : (L j : ℝ) = ((j : ℝ)+1)^2 := by unfold L selectorPhysicalStageLength; push_cast; rfl
    rw [show -V^2/(2*(W j : ℝ)*B'^2) = -(1/(2*B'^2))*((j : ℝ)+1)^2 by
      rw [neg_div,hr]; ring,hL]
    simp only [mul_add]
    have hH : H j+1 ≤ (b^2+3)*(root j)^2 := (Nat.le_succ _).trans (henv j).1
    have h₀ : c*(H j+1)^7*((H j+2)^2*(2*radius j+1)*stride j) ≤ cmax*(root j)^e := by
      calc
        _ ≤ c*((b^2+3)*(root j)^2)^7*
            (((b^2+3)*(root j)^2)^2*((2*C₀+1)*(root j)^2)*(B*(root j)^14)) := by
            gcongr
            exact (henv j).1
            exact (henv j).2.2.1
            exact (henv j).2.2.2.1
        _ = c₀*(root j)^34 := by unfold c₀; rw [mul_pow,mul_pow,← pow_mul,← pow_mul]; ring
        _ ≤ cmax*(root j)^e := by
          apply Nat.mul_le_mul
          · dsimp [cmax]; omega
          · exact pow_le_pow_right₀ (hroot j) (by dsimp [e]; omega)
    have h₁ : c*(H j+1)^7*(4*(W j+1)) ≤ cmax*(root j)^e := by
      calc
        _ ≤ c*((b^2+3)*(root j)^2)^7*(8*(root j)^2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hH 7)) (henv j).2.2.2.2
        _ = c₁*(root j)^16 := by unfold c₁; rw [mul_pow,← pow_mul]; ring
        _ ≤ cmax*(root j)^e := by
          apply Nat.mul_le_mul
          · dsimp [cmax]; omega
          · exact pow_le_pow_right₀ (hroot j) (by dsimp [e]; omega)
    have h₂ : c*(H j+1)^7 ≤ cmax*(root j)^e := by
      calc
        _ ≤ c*((b^2+3)*(root j)^2)^7 := by gcongr
        _ = c₂*(root j)^14 := by unfold c₂; rw [mul_pow,← pow_mul]; ring
        _ ≤ cmax*(root j)^e := by
          apply Nat.mul_le_mul
          · dsimp [cmax]; omega
          · exact pow_le_pow_right₀ (hroot j) (by dsimp [e]; omega)
    have h₀' : (c : ℝ≥0∞)*((H j+1 : ℕ) : ℝ≥0∞)^7*
        (((H j+2 : ℕ) : ℝ≥0∞)^2*((2*radius j+1 : ℕ) : ℝ≥0∞)*(stride j : ℝ≥0∞)) ≤
        (cmax : ℝ≥0∞)*(root j : ℝ≥0∞)^e := by exact_mod_cast h₀
    have h₁' : (c : ℝ≥0∞)*((H j+1 : ℕ) : ℝ≥0∞)^7*((4*(W j+1) : ℕ) : ℝ≥0∞) ≤
        (cmax : ℝ≥0∞)*(root j : ℝ≥0∞)^e := by exact_mod_cast h₁
    have h₂' : (c : ℝ≥0∞)*((H j+1 : ℕ) : ℝ≥0∞)^7 ≤
        (cmax : ℝ≥0∞)*(root j : ℝ≥0∞)^e := by exact_mod_cast h₂
    refine add_le_add (add_le_add ?_ ?_) ?_
    · simpa only [mul_assoc] using mul_le_mul_left h₀' (ENNReal.ofReal ((2 : ℝ)^(-τ j)))
    · simpa only [mul_assoc,Nat.mul_add] using mul_le_mul_left h₁'
        (ENNReal.ofReal (Real.exp (-(1/(2*B'^2))*((j : ℝ)+1)^2)))
    · simpa only [mul_assoc] using mul_le_mul_left h₂'
        (ENNReal.ofReal (Real.exp (-γ*((j : ℝ)+1)^2)))
  filter_upwards [hae₀,hae₁,hae₂,hae₃] with raw h₀ h₁ h₂ h₃
  filter_upwards [h₀,h₁,h₂,h₃] with j hj₀ hj₁ hj₂ hj₃
  exact ⟨hj₀,hj₁,hj₂,hj₃⟩

end
end Agafonov.Algthermo.Heads
