module
public import Agafonov.Algthermo.SelectorCycles
@[expose] public section

/-!
# Duration variation in at least one parity stream

The paired source/front comparison in *Selection-based multi-head
Kamae–Weiss* (§§3.12.8, 3.14.10) shares one retained parity
stream. If both choices of shared parity bounded duration variation,
cross-feeding the two retained streams would bound the unconditional
variation at a fixed count.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

private theorem selector_run_mem_class {A Q : Type} (S : Selector A Q) (C : Finset Q)
    (hC : ClosedLetterClass S.step C) (s : Q) (hs : s ∈ C) (w : List A) : S.run s w ∈ C := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih (S.step s a) (hC.2.1 s hs a)

private theorem selector_run_fold_path {A Q : Type*} (S : Selector A Q) (s : Q) (w : List A) :
    S.run s w = w.foldl S.step s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (S.step s a)

/-- Before reading any selected letter there is a prefix ending at the first
retained pre-read vertex of the given walk. -/
theorem selector_first_keep_word {A Q : Type*} (S : Selector A Q)
    (s : Q) (w : List A) (h : S.keep (S.run s w) = true) :
    ∃ u, S.select s u = [] ∧ S.keep (S.run s u) = true := by
  induction w generalizing s with
  | nil => exact ⟨[],rfl,h⟩
  | cons a w ih =>
      cases hkeep : S.keep s
      · obtain ⟨u,hu,hend⟩ := ih (S.step s a) h
        exact ⟨a::u,by simpa [Selector.select,hkeep] using hu,hend⟩
      · exact ⟨[],rfl,hkeep⟩

/-- Every finite retained word can be fed to a selector in a
closed communicating class with a retained state. -/
theorem selectorClass_select_surjective {A Q : Type} (S : Selector A Q) (C : Finset Q)
    (hC : ClosedLetterClass S.step C) (z : Q) (hz : z ∈ C) (hk : S.keep z = true)
    (s : Q) (hs : s ∈ C) (w : List A) : ∃ u, S.select s u = w := by
  induction w generalizing s with
  | nil => exact ⟨[],rfl⟩
  | cons a w ih =>
      obtain ⟨v,hv⟩ := hC.2.2 s hs z hz
      rw [← selector_run_fold_path S] at hv
      obtain ⟨p,hp,hkeep⟩ := selector_first_keep_word S s v (hv.symm ▸ hk)
      let t := S.run s p
      obtain ⟨u,hu⟩ := ih (S.step t a) (hC.2.1 t (selector_run_mem_class S C hC s hs p) a)
      refine ⟨p++(a::u),?_⟩
      rw [Selector.select_append,hp,List.nil_append]
      simp [Selector.select,hkeep,hu,t]

/-- Split the selected word into its even and odd letters,
preserving order within each parity. -/
def selectorParitySplit {A : Type*} : List A → List A × List A
  | [] => ([],[])
  | a::w => (a::(selectorParitySplit w).2,(selectorParitySplit w).1)

/-- The even and odd subsequences have their respective rounded
half-lengths. -/
theorem selectorParitySplit_lengths {A : Type*} (w : List A) :
    (selectorParitySplit w).1.length = (w.length+1)/2 ∧
      (selectorParitySplit w).2.length = w.length/2 := by
  induction w with
  | nil => simp [selectorParitySplit]
  | cons a w ih =>
      constructor <;> simp only [selectorParitySplit,List.length_cons,ih.1,ih.2]
      omega

private theorem selectorParity_cross {A : Type*} (u v : List A) (h : u.length = v.length) :
    (∃ p, p.length = u.length ∧ selectorParitySplit p = ((selectorParitySplit u).1,(selectorParitySplit v).2)) ∧
    (∃ q, q.length = v.length ∧ selectorParitySplit q = ((selectorParitySplit v).1,(selectorParitySplit u).2)) := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => exact ⟨⟨[],rfl,rfl⟩,⟨[],rfl,rfl⟩⟩
      | cons b v => simp at h
  | cons a u ih =>
      cases v with
      | nil => simp at h
      | cons b v =>
          have hlen : u.length = v.length := by simpa using h
          obtain ⟨⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩ := ih v hlen
          refine ⟨⟨a::q,by simp only [List.length_cons,hq,hlen],?_⟩,
            ⟨b::p,by simp only [List.length_cons,hp,hlen],?_⟩⟩
          · simp only [selectorParitySplit,hq']
          · simp only [selectorParitySplit,hp']

/-- Bounds at a fixed selected count under either fixed parity
imply a bound on duration variation under no shared letters. -/
theorem selectorClass_duration_of_parities {A Q : Type} {B : Type*} (S : Selector A Q) (f : A → B)
    (C : Finset Q) (hC : ClosedLetterClass S.step C) (z : Q) (hz : z ∈ C) (hk : S.keep z = true)
    (s : Q) (hs : s ∈ C) (U V : ℕ)
    (heven : ∀ u v : List A, (S.select s u).length = (S.select s v).length →
      (selectorParitySplit ((S.select s u).map f)).1 = (selectorParitySplit ((S.select s v).map f)).1 →
      u.length ≤ v.length+U)
    (hodd : ∀ u v : List A, (S.select s u).length = (S.select s v).length →
      (selectorParitySplit ((S.select s u).map f)).2 = (selectorParitySplit ((S.select s v).map f)).2 →
      u.length ≤ v.length+V)
    (u v : List A) (h : (S.select s u).length = (S.select s v).length) :
    u.length ≤ v.length+U+V := by
  have hmap (w : List A) : selectorParitySplit (w.map f) =
      (((selectorParitySplit w).1).map f,((selectorParitySplit w).2).map f) := by
    induction w with
    | nil => rfl
    | cons a w ih => simp only [List.map_cons,selectorParitySplit,ih]
  obtain ⟨p,hp,hp'⟩ := (selectorParity_cross (S.select s u) (S.select s v) h).1
  obtain ⟨w,hw⟩ := selectorClass_select_surjective S C hC z hz hk s hs p
  have h₁ := heven u w (by rw [hw,hp]) (by simp only [hw,hmap,hp'])
  have h₂ := hodd w v (by rw [hw,hp,h]) (by simp only [hw,hmap,hp'])
  omega

private theorem selector_return_power {A Q : Type*} (S : Selector A Q) (s : Q) (w : List A)
    (h : S.run s w = s) (n : ℕ) :
    let u := (List.replicate n w).flatten
    u.length = n*w.length ∧ (S.select s u).length = n*(S.select s w).length := by
  intro u
  induction n with
  | zero => simp [u]
  | succ n ih =>
      change (w++(List.replicate n w).flatten).length = (n+1)*w.length ∧
        (S.select s (w++(List.replicate n w).flatten)).length = (n+1)*(S.select s w).length
      rw [Selector.select_append,h,List.length_append,List.length_append,ih.1,ih.2]
      constructor <;> ring

/-- Distinct positive return ratios exclude uniform duration
bounds for both shared parity choices. -/
theorem selectorClass_parity_duration_variation {A Q : Type} {B : Type*} (S : Selector A Q) (f : A → B)
    (C : Finset Q) (hC : ClosedLetterClass S.step C) (s : Q) (hs : s ∈ C) (hk : S.keep s = true)
    (u v : List A) (hu : S.run s u = s) (hv : S.run s v = s)
    (hneq : (S.select s u).length*v.length ≠ (S.select s v).length*u.length) :
    (¬ ∃ U : ℕ, ∀ a b : List A, (S.select s a).length = (S.select s b).length →
      (selectorParitySplit ((S.select s a).map f)).1 = (selectorParitySplit ((S.select s b).map f)).1 →
      a.length ≤ b.length+U) ∨
    (¬ ∃ V : ℕ, ∀ a b : List A, (S.select s a).length = (S.select s b).length →
      (selectorParitySplit ((S.select s a).map f)).2 = (selectorParitySplit ((S.select s b).map f)).2 →
      a.length ≤ b.length+V) := by
  by_contra! h
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩⟩ := h
  let n := U+V+1
  let A' := (S.select s v).length*u.length
  let B' := (S.select s u).length*v.length
  let a := (List.replicate (n*(S.select s v).length) u).flatten
  let b := (List.replicate (n*(S.select s u).length) v).flatten
  have ha := selector_return_power S s u hu (n*(S.select s v).length)
  have hb := selector_return_power S s v hv (n*(S.select s u).length)
  have he : (S.select s a).length = (S.select s b).length := by
    rw [ha.2,hb.2]
    ring
  have h₁ := selectorClass_duration_of_parities S f C hC s hs hk s hs U V hU hV a b he
  have h₂ := selectorClass_duration_of_parities S f C hC s hs hk s hs U V hU hV b a he.symm
  have ha' : a.length = n*A' := ha.1.trans (Nat.mul_assoc _ _ _)
  have hb' : b.length = n*B' := hb.1.trans (Nat.mul_assoc _ _ _)
  rw [ha',hb'] at h₁ h₂
  rcases lt_or_gt_of_ne hneq with hlt|hlt
  · have H := Nat.mul_le_mul_left n (show B'+1 ≤ A' from hlt)
    rw [Nat.mul_add,Nat.mul_one] at H
    omega
  · have H := Nat.mul_le_mul_left n (show A'+1 ≤ B' from hlt)
    rw [Nat.mul_add,Nat.mul_one] at H
    omega

end Agafonov.Algthermo.Heads
