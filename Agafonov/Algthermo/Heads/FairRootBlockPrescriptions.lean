module
public import Agafonov.Algthermo.Heads.FairRootCylinderProduct
@[expose] public section

/-!
# Finite prescriptions on independent blocks of primitive roots

A prescribed physical transcript in *Selection-based multi-head
Kamae–Weiss* (§3.14.10) uses finitely many possibly repeated root
addresses in each block. On independently refreshed arrays its
cylinder mass multiplies across block boundaries.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped Classical ENNReal

/-- The cylinder of all assignments realizing a finite list of root prescriptions. -/
def rootPrescription {I : Type*} (l : List (I × Fin 2)) : Set (I → Fin 2) :=
  {x | ∀ a ∈ l, x a.1 = a.2}

/-- A root prescription can equivalently use its finite position index. -/
theorem rootPrescription_eq_queries {I : Type*} (l : List (I × Fin 2)) :
    rootPrescription l = {x | ∀ i : Fin l.length, x l[i.val].1 = l[i.val].2} := by
  ext x
  constructor
  · intro h i
    exact h _ (List.getElem_mem i.isLt)
  · intro h a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
    exact h ⟨i,hi⟩

/-- Each finite prescription is measurable, including inconsistent prescriptions. -/
theorem rootPrescription_measurable {I : Type*} (l : List (I × Fin 2)) :
    MeasurableSet (rootPrescription l) := by
  rw [rootPrescription_eq_queries]
  have he : {x : I → Fin 2 | ∀ i : Fin l.length, x l[i.val].1 = l[i.val].2} =
      ⋂ i : Fin l.length, (fun x : I → Fin 2 => x l[i.val].1) ⁻¹' {l[i.val].2} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iInter (fun i => (measurable_pi_apply l[i.val].1) (measurableSet_singleton _))

/-- A finite prescription's mass is unchanged by an injective address map. -/
theorem rootPrescription_map_mass {I J : Type*} [DecidableEq I] [DecidableEq J]
    (f : I → J) (hf : Function.Injective f) (l : List (I × Fin 2)) :
    fairRootLaw J (rootPrescription (l.map (fun a => (f a.1,a.2)))) =
      fairRootLaw I (rootPrescription l) := by
  have he : rootPrescription (l.map (fun a => (f a.1,a.2))) =
      {x : J → Fin 2 | ∀ i : Fin l.length, x (f l[i.val].1) = l[i.val].2} := by
    rw [rootPrescription_eq_queries]
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h i
      simpa only [List.getElem_map] using h ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
    · intro h i
      simpa only [List.getElem_map] using h ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
  let a : Fin 0 → J := Fin.elim0
  let u : Fin 0 → Fin 2 := Fin.elim0
  have H := fairRoot_cylinderProduct a (fun i : Fin l.length => l[i.val].1) u
    (fun i => l[i.val].2) f hf (fun i _ => Fin.elim0 i)
  have hempty : {x : J → Fin 2 | ∀ i : Fin 0, x (a i) = u i} = Set.univ := by
    ext x; exact ⟨fun _ => Set.mem_univ _,fun _ i => Fin.elim0 i⟩
  have hdrop : {x : J → Fin 2 | (∀ i : Fin 0, x (a i) = u i) ∧
      ∀ i : Fin l.length, x (f l[i.val].1) = l[i.val].2} =
      {x | ∀ i : Fin l.length, x (f l[i.val].1) = l[i.val].2} := by
    ext x; exact ⟨fun h => h.2,fun h => ⟨fun i => Fin.elim0 i,h⟩⟩
  rw [he,rootPrescription_eq_queries,← hdrop,H,hempty,measure_univ,one_mul]

/-- Appending a row-zero prescription and a shifted tail prescription
multiplies their masses under independent block arrays. -/
theorem rootPrescription_block_mass {I : Type*} [DecidableEq I]
    (a : List (I × Fin 2)) (b : List ((ℕ × I) × Fin 2)) :
    fairRootLaw (ℕ × I) (rootPrescription
      (a.map (fun p => ((0,p.1),p.2)) ++ b.map (fun p => ((p.1.1+1,p.1.2),p.2)))) =
    fairRootLaw I (rootPrescription a)*fairRootLaw (ℕ × I) (rootPrescription b) := by
  let f (r : I) : ℕ × I := (0,r)
  let g (r : ℕ × I) : ℕ × I := (r.1+1,r.2)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have hg : Function.Injective g := by
    intro p q h
    apply Prod.ext
    · have e := congrArg (fun r : ℕ × I => r.1) h
      change p.1+1 = q.1+1 at e
      omega
    · have e := congrArg (fun r : ℕ × I => r.2) h
      exact e
  have hsplit : rootPrescription (a.map (fun p => (f p.1,p.2)) ++ b.map (fun p => (g p.1,p.2))) =
      {x : ℕ × I → Fin 2 | (∀ i : Fin a.length, x (f a[i.val].1) = a[i.val].2) ∧
        (∀ j : Fin b.length, x (g b[j.val].1) = b[j.val].2)} := by
    ext x
    change (∀ z : (ℕ × I) × Fin 2, z ∈ _ → x z.1 = z.2) ↔ _
    simp only [List.mem_append,List.mem_map,Set.mem_ofPred_eq]
    constructor
    · intro h
      constructor
      · intro i
        exact h _ (Or.inl ⟨a[i.val],List.getElem_mem i.isLt,rfl⟩)
      · intro j
        exact h _ (Or.inr ⟨b[j.val],List.getElem_mem j.isLt,rfl⟩)
    · rintro ⟨h₀,h₁⟩ z (hz|hz)
      · obtain ⟨p,hp,rfl⟩ := hz
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
        exact h₀ ⟨i,hi⟩
      · obtain ⟨p,hp,rfl⟩ := hz
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
        exact h₁ ⟨i,hi⟩
  change fairRootLaw (ℕ × I) (rootPrescription (a.map (fun p => (f p.1,p.2)) ++ b.map (fun p => (g p.1,p.2)))) = _
  rw [hsplit]
  have H := fairRoot_cylinderProduct (fun i : Fin a.length => f a[i.val].1)
    (fun j : Fin b.length => b[j.val].1) (fun i => a[i.val].2) (fun j => b[j.val].2) g hg
    (fun i j h => by
      have he : (g b[j.val].1).1 = 0 := by rw [← h]
      have hn : 0 < (g b[j.val].1).1 := Nat.succ_pos _
      rw [he] at hn
      omega)
  rw [H,rootPrescription_eq_queries (l := b)]
  have E : {x : ℕ × I → Fin 2 | ∀ i : Fin a.length, x (f a[i.val].1) = a[i.val].2} =
      rootPrescription (a.map (fun p => (f p.1,p.2))) := by
    ext x
    change _ ↔ (∀ z : (ℕ × I) × Fin 2, z ∈ _ → x z.1 = z.2)
    constructor
    · intro h z hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
      exact h ⟨i,hi⟩
    · intro h i
      exact h _ (List.mem_map.mpr ⟨a[i.val],List.getElem_mem i.isLt,rfl⟩)
  rw [E,rootPrescription_map_mass f hf]

end Agafonov.Algthermo.Heads
