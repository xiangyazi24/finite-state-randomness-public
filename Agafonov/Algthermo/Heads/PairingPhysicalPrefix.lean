module
public import Agafonov.Algthermo.Heads.PairingPrefixDominance
@[expose] public section

/-!
# Flag fairness and comparison at physical cutoffs

In the three-head pairing source (§7.2), an arbitrary physical
prefix separates into its two flag columns and two data columns.
The reference law gives a fair next flag, and the actual law
is polynomially dominated at the same physical cutoff.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- The roots of the flag columns already read at a physical cutoff. -/
def pairingPrefixFlags (n : ℕ) : Finset (Fin 2 × ℕ) :=
  ((Finset.range ((n+3)/4)).image (fun i => (0,i))) ∪
    ((Finset.range ((n+2)/4)).image (fun i => (1,i)))

private def flagPrescription (w : ℕ → Fin 2) (j : Fin 2 × ℕ) : Fin 2 :=
  w (4*j.2+j.1.val)

private def flagPrefixSet (n : ℕ) (w : ℕ → Fin 2) : Set (Fin 2 × ℕ → Fin 2) :=
  {f | ∀ j ∈ pairingPrefixFlags n, f j = flagPrescription w j}

private def srcPositions (n : ℕ) : Finset ℕ := Finset.range ((n+1)/4)
private def copyPositions (n : ℕ) : Finset ℕ := Finset.range (n/4)

private theorem flagPrefixSet_split (n : ℕ) (w : ℕ → Fin 2) (f : Fin 2 × ℕ → Fin 2) :
    f ∈ flagPrefixSet n w ↔
      (∀ i, 4*i < n → f (0,i) = w (4*i)) ∧
        (∀ i, 4*i+1 < n → f (1,i) = w (4*i+1)) := by
  constructor
  · intro h
    constructor <;> intro i hi
    · have hm : (0,i) ∈ pairingPrefixFlags n := by
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨i,Finset.mem_range.mpr (by omega),rfl⟩))
      simpa [flagPrescription] using h _ hm
    · have hm : (1,i) ∈ pairingPrefixFlags n := by
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨i,Finset.mem_range.mpr (by omega),rfl⟩))
      exact h _ hm
  · rintro ⟨h₀,h₁⟩ j hj
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      have h := h₀ i (by have := Finset.mem_range.mp hi; omega)
      simpa [flagPrescription] using h
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact h₁ i (by have := Finset.mem_range.mp hi; omega)

private theorem prefixWord_columns (x w : ℕ → Fin 2) (n : ℕ) :
    (∀ t < n, x t = w t) ↔
      (∀ i, 4*i < n → x (4*i) = w (4*i)) ∧
      (∀ i, 4*i+1 < n → x (4*i+1) = w (4*i+1)) ∧
      (∀ i : srcPositions n, x (4*i.val+2) = w (4*i.val+2)) ∧
      ∀ i : copyPositions n, x (4*i.val+3) = w (4*i.val+3) := by
  constructor
  · intro h
    refine ⟨fun i hi => h _ hi,fun i hi => h _ hi,fun i => h _ ?_,fun i => h _ ?_⟩
    · have hi : i.val < (n+1)/4 := Finset.mem_range.mp i.property
      omega
    · have hi : i.val < n/4 := Finset.mem_range.mp i.property
      omega
  · rintro ⟨hA,hB,hU,hD⟩ t ht
    have hmod : t%4 < 4 := Nat.mod_lt t (by decide)
    generalize hr : t%4 = r at hmod
    interval_cases r
    · have he : t = 4*(t/4) := by omega
      conv_lhs => rw [he]
      conv_rhs => rw [he]
      exact hA _ (by omega)
    · have he : t = 4*(t/4)+1 := by omega
      conv_lhs => rw [he]
      conv_rhs => rw [he]
      exact hB _ (by omega)
    · have he : t = 4*(t/4)+2 := by omega
      have hi : t/4 ∈ srcPositions n := Finset.mem_range.mpr (by omega)
      simpa only [← he] using hU ⟨t/4,hi⟩
    · have he : t = 4*(t/4)+3 := by omega
      have hi : t/4 ∈ copyPositions n := Finset.mem_range.mpr (by omega)
      simpa only [← he] using hD ⟨t/4,hi⟩

private theorem reference_aligned (z : PairingReferenceSpace) (i : ℕ) :
    pairingReferenceTape z (4*i) = z.1 (0,i) ∧
    pairingReferenceTape z (4*i+1) = z.1 (1,i) ∧ pairingReferenceTape z (4*i+2) = z.2 (Sum.inl i) := by
  refine ⟨?_,?_,?_⟩
  · rw [pairingReferenceTape,show (4*i)%4=0 by omega,show (4*i)/4=i by omega]
    rfl
  · rw [pairingReferenceTape,show (4*i+1)%4=1 by omega,show (4*i+1)/4=i by omega]
    rfl
  · rw [pairingReferenceTape,show (4*i+2)%4=2 by omega,show (4*i+2)/4=i by omega]
    rfl

private theorem reference_prefix_event (n : ℕ) (w : ℕ → Fin 2) :
    {z | ∀ t < n, pairingReferenceTape z t = w t} =
      pairingReferenceEvent (flagPrefixSet n w) (srcPositions n) (copyPositions n)
        (fun i => w (4*i.val+2)) (fun i => w (4*i.val+3)) := by
  ext z
  rw [Set.mem_ofPred_eq,prefixWord_columns,pairingReferenceEvent,Set.mem_ofPred_eq,flagPrefixSet_split]
  simp only [(reference_aligned z _).1,(reference_aligned z _).2.1,(reference_aligned z _).2.2,and_assoc]

private theorem actual_prefix_event (n : ℕ) (w : ℕ → Fin 2) :
    {z | ∀ t < n, pairedProductTape z t = w t} =
      pairedProductEvent (flagPrefixSet n w) (srcPositions n) (copyPositions n)
        (fun i => w (4*i.val+2)) (fun i => w (4*i.val+3)) := by
  ext z
  rw [Set.mem_ofPred_eq,prefixWord_columns,pairedProductEvent,Set.mem_ofPred_eq,flagPrefixSet_split]
  have h (i : ℕ) := pairingTape_roles (fun j => z.1 (0,j)) (fun j => z.1 (1,j))
    (fun j => z.2 (Sum.inl j)) (fun j => z.2 (Sum.inr j)) i
  simp only [pairedProductTape,(h _).1,(h _).2.1,(h _).2.2.1,and_assoc]

/-- Every physical prefix cylinder of the actual tape has at
most a linear factor more mass than the same reference cylinder. -/
theorem pairedProduct_cylinder_le (n : ℕ) (w : ℕ → Fin 2) :
    pairingReferenceLaw {z | ∀ t < n, pairedProductTape z t = w t} ≤
      (2 : ℝ≥0∞)*((n+1 : ℕ) : ℝ≥0∞)*pairingReferenceLaw {z | ∀ t < n, pairingReferenceTape z t = w t} := by
  rw [actual_prefix_event,reference_prefix_event]
  apply pairingPrefix_probability_le
  · apply measurableSet_of_finite_root_read (pairingPrefixFlags n) (flagPrefixSet n w)
    intro x y h
    constructor <;> intro hx i hi
    · exact (h i hi).symm.trans (hx i hi)
    · exact (h i hi).trans (hx i hi)
  · intro j hj
    have hj' : j < n/4 := Finset.mem_range.mp hj
    omega

/-- The next flag conditional on a complete physical prefix is fair
under the reference law, in either flag column. -/
theorem pairingReference_nextFlag (n : ℕ) (hn : n%4 < 2) (w : ℕ → Fin 2) (bit : Fin 2) :
    pairingReferenceLaw {z | (∀ t < n, pairingReferenceTape z t = w t) ∧ pairingReferenceTape z n = bit} =
      pairingReferenceLaw {z | ∀ t < n, pairingReferenceTape z t = w t}*(2 : ℝ≥0∞)⁻¹ := by
  let j := n/4
  let t : Fin 2 × ℕ := (⟨n%4,hn⟩,j)
  let Q := pairingPrefixFlags n
  let P := flagPrefixSet n w
  have ht : t ∉ Q := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      have h₀ : n%4 = 0 := (congrArg (fun v : Fin 2 × ℕ => v.1.val) he).symm
      have h₁ : i = j := congrArg Prod.snd he
      have h₂ := Finset.mem_range.mp hi
      dsimp [j] at h₁
      omega
    · obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
      have h₀ : n%4 = 1 := (congrArg (fun v : Fin 2 × ℕ => v.1.val) he).symm
      have h₁ : i = j := congrArg Prod.snd he
      have h₂ := Finset.mem_range.mp hi
      dsimp [j] at h₁
      omega
  have hm (z : PairingReferenceSpace) : pairingReferenceTape z n = z.1 t := by
    have hh := hn
    generalize he : n%4 = s at hh
    interval_cases s
    · rw [pairingReferenceTape,he]
      exact congrArg (fun i : Fin 2 => z.1 (i,j)) (Fin.ext he.symm)
    · rw [pairingReferenceTape,he]
      exact congrArg (fun i : Fin 2 => z.1 (i,j)) (Fin.ext he.symm)
  let u (i : srcPositions n) := w (4*i.val+2)
  let v (i : copyPositions n) := w (4*i.val+3)
  have hE : {z | (∀ t < n, pairingReferenceTape z t = w t) ∧ pairingReferenceTape z n = bit} =
      pairingReferenceEvent (P ∩ {f | f t = bit}) (srcPositions n) (copyPositions n) u v := by
    ext z
    change (z ∈ {z | ∀ t < n, pairingReferenceTape z t = w t} ∧ _) ↔ _
    rw [reference_prefix_event,hm]
    simp only [pairingReferenceEvent,Set.mem_ofPred_eq,Set.mem_inter_iff,P,u,v]
    tauto
  rw [hE,reference_prefix_event]
  refine pairingReference_freshFlag Q (flagPrescription w) j ?_ ?_ (srcPositions n) (copyPositions n) ?_ ?_ u v t ht bit
  · intro i hi
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr (by change i < n/4 at hi; omega),rfl⟩))
  · intro i hi
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
      ⟨i,Finset.mem_range.mpr (by change i < n/4 at hi; omega),rfl⟩))
  · intro i hi
    have h : i < (n+1)/4 := Finset.mem_range.mp hi
    change i < n/4
    omega
  · intro i hi
    exact Finset.mem_range.mp hi

end
end Agafonov.Algthermo.Heads
