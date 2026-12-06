module
public import Agafonov.Algthermo.Heads.BlindSlots
public import Agafonov.Algthermo.Heads.FairWindowIndependence
@[expose] public section

/-!
# Independence of four-flank qualifications

The source neighborhoods in the physical stage of the restricted
blind separator (§2.2) have disjoint flanks. For fixed centers in
the virtual target continuation, the qualification decisions
are independent and their success probability is one sixteenth.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped BigOperators ENNReal Classical

noncomputable section

def flankOffset : Fin 4 → ℕ := ![0,1,3,4]

def flankWord : Fin 4 → Fin 2 := ![0,1,1,0]

private theorem flankOffset_injective : Function.Injective flankOffset := by
  decide

private theorem flankOffset_le (i : Fin 4) : flankOffset i ≤ 4 := by
  fin_cases i <;> decide

def flankAddress (c : ℕ) (i : Fin 4) : ℕ := c-2+flankOffset i

private theorem flankAddress_injective {n : ℕ} (c : Fin n → ℕ)
    (hmin : ∀ i, 2 ≤ c i) (hspace : ∀ i j, i ≠ j → c i+5 ≤ c j ∨ c j+5 ≤ c i) :
    Function.Injective (fun p : (_ : Fin n) × Fin 4 => flankAddress (c p.1) p.2) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ h
  have hmin₁ := hmin i
  have hmin₂ := hmin j
  have h₁ := flankOffset_le r
  have h₂ := flankOffset_le s
  change c i-2+flankOffset r = c j-2+flankOffset s at h
  have he : i = j := by
    by_contra hne
    have hd := hspace i j hne
    omega
  subst j
  have hs : r = s := flankOffset_injective (by omega)
  subst s
  rfl

private theorem flankWord_mass :
    fairRootLaw (Fin 4) {x | x = flankWord} = (1/16 : ℝ≥0∞) := by
  have he : {x : Fin 4 → Fin 2 | x = flankWord} = {x : Fin 4 → Fin 2 | ∀ i, x i = flankWord i} :=
    Set.ext (fun _ => ⟨congrFun, funext⟩)
  rw [he]
  have h := fairRoot_injective_mass (id : Fin 4 → Fin 4) flankWord Function.injective_id
  rw [Fintype.card_fin] at h
  calc
    _ = ((2 : ℝ≥0∞)⁻¹)^4 := h
    _ = _ := by rw [← ENNReal.inv_pow,one_div]; norm_num

/-- Four-flank qualification for one source center. Its center
letter is never consulted. -/
def blindFlankQualified (x : ℕ → Fin 2) (c : ℕ) : Bool :=
  decide ((fun i => x (flankAddress c i)) = flankWord)

/-- On a center with room for two left neighbors, qualification is
exactly the four prescribed flank values. -/
theorem blindFlankQualified_iff (x : ℕ → Fin 2) (c : ℕ) (hc : 2 ≤ c) :
    blindFlankQualified x c = true ↔
      x (c-2) = 0 ∧ x (c-1) = 1 ∧ x (c+1) = 1 ∧ x (c+2) = 0 := by
  have h₁ : c-2+1 = c-1 := by omega
  have h₃ : c-2+3 = c+1 := by omega
  have h₄ : c-2+4 = c+2 := by omega
  simp only [blindFlankQualified,decide_eq_true_eq,funext_iff]
  constructor
  · intro h
    exact ⟨by simpa [flankAddress,flankOffset,flankWord] using h (0 : Fin 4),
      by simpa [flankAddress,flankOffset,flankWord,h₁] using h (1 : Fin 4),
      by simpa [flankAddress,flankOffset,flankWord,h₃] using h (2 : Fin 4),
      by simpa [flankAddress,flankOffset,flankWord,h₄] using h (3 : Fin 4)⟩
  · rintro ⟨ha,hb,hd,he⟩ i
    fin_cases i <;> simp [flankAddress,flankOffset,flankWord,h₁,h₃,h₄,ha,hb,hd,he]

/-- Flank qualification at an earlier candidate depends on no
source letter at or beyond a later center five cells away. -/
theorem blindFlankQualified_congr_below (x y : ℕ → Fin 2) (c d : ℕ) (hcd : c+5 ≤ d)
    (h : ∀ i < d, x i = y i) : blindFlankQualified x c = blindFlankQualified y c := by
  unfold blindFlankQualified
  have he (j : Fin 4) : flankAddress c j < d := by
    fin_cases j <;> norm_num [flankAddress,flankOffset] <;> omega
  have H : (fun i => x (flankAddress c i)) = fun i => y (flankAddress c i) :=
    funext (fun i => h _ (he i))
  simp only [H]

/-- At a source center with all four flanks, its qualification
is unchanged when only letters in the center's residue modulo
three are modified. -/
theorem blindFlankQualified_congr_other_residues (x y : ℕ → Fin 2) (c : ℕ) (hc : 2 ≤ c)
    (h : ∀ i, i%3 ≠ c%3 → x i = y i) : blindFlankQualified x c = blindFlankQualified y c := by
  apply Bool.eq_iff_iff.mpr
  rw [blindFlankQualified_iff x c hc,blindFlankQualified_iff y c hc,
    h (c-2) (by omega),h (c-1) (by omega),h (c+1) (by omega),h (c+2) (by omega)]

/-- Distinct physical source centers with disjoint radius-two
neighborhoods have independent four-flank qualifications. -/
theorem blindFlank_product {n : ℕ} (c : Fin n → ℕ)
    (hmin : ∀ i, 2 ≤ c i) (hspace : ∀ i j, i ≠ j → c i+5 ≤ c j ∨ c j+5 ≤ c i)
    (w : Fin n → Bool) :
    fairRootLaw ℕ {x | (fun i => blindFlankQualified x (c i)) = w} =
      ∏ i, if w i then (1/16 : ℝ≥0∞) else 15/16 := by
  let addr (i : Fin n) (j : Fin 4) := flankAddress (c i) j
  let test (_ : Fin n) (x : Fin 4 → Fin 2) := decide (x = flankWord)
  have H := fairRoot_window_test_product (fun _ => 4) addr
    (flankAddress_injective c hmin hspace) test w
  change fairRootLaw ℕ {x | (fun i => test i (fun j => x (addr i j))) = w} = _
  rw [H]
  apply Finset.prod_congr rfl
  intro i _
  cases h : w i
  · have he : {x : Fin 4 → Fin 2 | test i x = false} = {x | x = flankWord}ᶜ := by
      ext x
      simp [test]
    rw [ite_eq_right Bool.false_ne_true,he]
    change fairRootLaw (Fin 4) ({flankWord}ᶜ) = _
    have hm : fairRootLaw (Fin 4) {flankWord} = (1/16 : ℝ≥0∞) := flankWord_mass
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),measure_univ,hm]
    have h₁ : (1/16 : ℝ≥0∞) = ENNReal.ofReal (1/16) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
    rw [h₁,← ENNReal.ofReal_one,← ENNReal.ofReal_sub,
      show (1 : ℝ)-1/16 = 15/16 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]; norm_num
  · simpa only [h,test,ite_true,decide_eq_true_eq] using flankWord_mass

end
end Agafonov.Algthermo.Heads
