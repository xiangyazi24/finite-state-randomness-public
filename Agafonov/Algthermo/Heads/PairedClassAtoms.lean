module
public import Agafonov.Algthermo.Heads.FiniteClassPhysicalAtoms
@[expose] public section

/-!
# Physical-time atoms for a selector with two fresh inputs

In the prescribed corridor world of *Selection-based multi-head
Kamae–Weiss* (§3.14), one labeled physical step has a leader bit
and an independent corridor bit. Reading them in two binary
steps transports the fixed-class atom estimate to this alphabet.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical

noncomputable section

private abbrev PairedLetters := Fin 2 × Fin 2

private def pairedClassStep {Q : Type} (step : Q → PairedLetters → Q)
    (s : Q × Option (Fin 2)) (b : Fin 2) : Q × Option (Fin 2) :=
  match s.2 with
  | none => (s.1,some b)
  | some a => (step s.1 (a,b),none)

private def pairedClassWeight {Q : Type} (wt : Q → PairedLetters → ℤ)
    (s : Q × Option (Fin 2)) (b : Fin 2) : ℤ :=
  s.2.elim 0 (fun a => wt s.1 (a,b))

private def pairedClassEncode (w : List PairedLetters) : List (Fin 2) :=
  w.flatMap (fun a => [a.1,a.2])

private theorem pairedClass_fold {Q : Type} (step : Q → PairedLetters → Q) (s : Q)
    (w : List PairedLetters) :
    (pairedClassEncode w).foldl (pairedClassStep step) (s,none) = (w.foldl step s,none) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (step s a)

private theorem pairedClass_closed {Q : Type} (step : Q → PairedLetters → Q)
    (C : Finset Q) (hC : ClosedLetterClass step C) :
    ClosedLetterClass (pairedClassStep step) (C.product (Finset.univ : Finset (Option (Fin 2)))) := by
  let D := C.product (Finset.univ : Finset (Option (Fin 2)))
  have hmem (s : Q × Option (Fin 2)) : s ∈ D ↔ s.1 ∈ C := by simp [D]
  obtain ⟨s,hs⟩ := hC.1
  refine ⟨⟨(s,none),(hmem _).2 hs⟩,?_,?_⟩
  · rintro ⟨q,a⟩ hq b
    have hq' : q ∈ C := (hmem _).1 hq
    apply (hmem _).2
    cases a with
    | none => exact hq'
    | some a => exact hC.2.1 q hq' (a,b)
  · rintro ⟨q,a⟩ hq ⟨r,b⟩ hr
    have hq' : q ∈ C := (hmem _).1 hq
    have hr' : r ∈ C := (hmem _).1 hr
    have hcore (p : Q) (hp : p ∈ C) :
        ∃ w : List (Fin 2), w.foldl (pairedClassStep step) (p,none) = (r,b) := by
      obtain ⟨v,hv⟩ := hC.2.2 p hp r hr'
      cases b with
      | none => exact ⟨pairedClassEncode v,(pairedClass_fold step p v).trans (congrArg (fun t => (t,none)) hv)⟩
      | some b =>
        refine ⟨pairedClassEncode v++[b],?_⟩
        rw [List.foldl_append,pairedClass_fold,hv]
        rfl
    cases a with
    | none => exact hcore q hq'
    | some a =>
      obtain ⟨w,hw⟩ := hcore (step q (a,0)) (hC.2.1 q hq' (a,0))
      exact ⟨0::w,hw⟩

private theorem pairedClass_no_potential {Q : Type} (step : Q → PairedLetters → Q)
    (wt : Q → PairedLetters → ℤ) (C : Finset Q)
    (h : ¬ ∃ d : ℝ, ∃ V : Q → ℝ, ∀ q ∈ C, ∀ a, (wt q a : ℝ) = d+V (step q a)-V q) :
    ¬ ∃ d : ℝ, ∃ V : Q × Option (Fin 2) → ℝ,
      ∀ q ∈ C.product (Finset.univ : Finset (Option (Fin 2))), ∀ a,
        (pairedClassWeight wt q a : ℝ) = d+V (pairedClassStep step q a)-V q := by
  rintro ⟨d,V,hV⟩
  apply h
  refine ⟨2*d,fun q => V (q,none),?_⟩
  rintro q hq ⟨a,b⟩
  have h₀ := hV (q,none) (by simp [hq]) a
  have h₁ := hV (q,some a) (by simp [hq]) b
  simp [pairedClassWeight,pairedClassStep] at h₀ h₁
  linarith only [h₀,h₁]

private theorem pairedClass_weight_of_encode {Q : Type} (step : Q → PairedLetters → Q)
    (wt : Q → PairedLetters → ℤ) (C : Finset Q) (hC : ClosedLetterClass step C)
    (s : Q) (hs : s ∈ C) (w : List PairedLetters) :
    let D := C.product (Finset.univ : Finset (Option (Fin 2)))
    let hD := pairedClass_closed step C hC
    rejoiningPathWeight (finiteClassStep (pairedClassStep step) hD)
      (fun q : D => pairedClassWeight wt q.val) (fun _ => 0) ⟨(s,none),by simp [hs]⟩
      (pairedClassEncode w) = rejoiningPathWeight step wt (fun _ => 0) s w := by
  intro D hD
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    have hs' := hC.2.1 s hs a
    change 0+(wt s a+rejoiningPathWeight (finiteClassStep (pairedClassStep step) hD)
      (fun q : D => pairedClassWeight wt q.val) (fun _ => 0) ⟨(step s a,none),by simp [hs']⟩
      (pairedClassEncode w)) = wt s a+rejoiningPathWeight step wt (fun _ => 0) (step s a) w
    rw [zero_add,ih (step s a) hs']

private theorem pairedClass_encode_prefix (z : ℕ → Fin 2) (n : ℕ) :
    pairedClassEncode (prefixList (fun i => (z (2*i),z (2*i+1))) n) = prefixList z (2*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+2 by omega,prefix_add,AdaptiveMultiheadGambler.prefixList_snoc']
    change pairedClassEncode (prefixList (fun i => (z (2*i),z (2*i+1))) n ++ [(z (2*n),z (2*n+1))]) = _
    simp only [pairedClassEncode,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil] at ih ⊢
    rw [ih,prefix_add z (2*n) 2]
    rfl

/-- The bundled two-input chain has a uniform point-mass bound
at every complete physical step of a fair paired-input tape. -/
theorem pairedClassPhysical_atom {Q : Type} (step : Q → (Fin 2 × Fin 2) → Q)
    (wt : Q → (Fin 2 × Fin 2) → ℤ) (C : Finset Q) (hC : ClosedLetterClass step C)
    (h : ¬ ∃ d : ℝ, ∃ V : Q → ℝ, ∀ q ∈ C, ∀ a, (wt q a : ℝ) = d+V (step q a)-V q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (s : Q), s ∈ C → ∀ (m : ℕ) (y : ℤ),
      fairRootLaw ℕ {z | rejoiningPathWeight step wt (fun _ => 0) s
        (prefixList (fun i => (z (2*i),z (2*i+1))) m) = y} ≤
        ENNReal.ofReal (B/Real.sqrt ((m : ℝ)+1)) := by
  let D := C.product (Finset.univ : Finset (Option (Fin 2)))
  let hD := pairedClass_closed step C hC
  obtain ⟨B,hB,hA⟩ := finiteClassPhysical_atom_of_no_potential
    (pairedClassStep step) (pairedClassWeight wt) D hD (pairedClass_no_potential step wt C h)
  refine ⟨B,hB,?_⟩
  intro s hs m y
  let s₀ : D := ⟨(s,none),by simp [D,hs]⟩
  have he : {z | rejoiningPathWeight step wt (fun _ => 0) s
      (prefixList (fun i => (z (2*i),z (2*i+1))) m) = y} =
      {z | rejoiningPathWeight (finiteClassStep (pairedClassStep step) hD)
        (fun q : D => pairedClassWeight wt q.val) (fun _ => 0) s₀ (prefixList z (2*m)) = y} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    rw [← pairedClass_encode_prefix z m]
    have H := pairedClass_weight_of_encode step wt C hC s hs
      (prefixList (fun i => (z (2*i),z (2*i+1))) m)
    exact Iff.of_eq (congrArg (fun d : ℤ => d = y) H).symm
  rw [he]
  refine (hA s₀ (2*m) y).trans (ENNReal.ofReal_le_ofReal ?_)
  apply div_le_div_of_nonneg_left hB.le (Real.sqrt_pos.2 (by positivity))
  apply Real.sqrt_le_sqrt
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) m]

end
end Agafonov.Algthermo.Heads
