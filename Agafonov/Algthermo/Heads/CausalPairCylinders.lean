module
public import Agafonov.Algthermo.Heads.FairRootCylinders
@[expose] public section

/-!
# Prescribed cylinders for two predictable reads per round

The adaptive source/front coupling in *Selection-based multi-head
Kamae–Weiss* (§3.14.9–12) chooses a leader root before reading it,
then chooses a fresh trailer or dummy root. A prescribed finite
round word determines all queried addresses in their proper order.
-/

namespace Agafonov.Algthermo.Heads

open scoped ENNReal

/-- Round history for a reader that chooses its next trailer
coordinate after seeing the current leader letter. -/
def causalPairWord {I : Type*} (leader : List (Fin 2 × Fin 2) → I)
    (trailer : List (Fin 2 × Fin 2) → Fin 2 → I) (x : I → Fin 2) : ℕ → List (Fin 2 × Fin 2)
  | 0 => []
  | n+1 =>
      let u := causalPairWord leader trailer x n
      let a := x (leader u)
      u++[(a,x (trailer u a))]

/-- Each round of the causal reader emits one complete pair. -/
theorem causalPairWord_length {I : Type*} (leader : List (Fin 2 × Fin 2) → I)
    (trailer : List (Fin 2 × Fin 2) → Fin 2 → I) (x : I → Fin 2) (n : ℕ) :
    (causalPairWord leader trailer x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [causalPairWord,List.length_append,List.length_singleton,ih]

/-- Taking an earlier physical cutoff of the paired history gives
the paired reader at that cutoff. -/
theorem causalPairWord_take {I : Type*} (leader : List (Fin 2 × Fin 2) → I)
    (trailer : List (Fin 2 × Fin 2) → Fin 2 → I) (x : I → Fin 2) (n m : ℕ) (h : m ≤ n) :
    (causalPairWord leader trailer x n).take m = causalPairWord leader trailer x m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
      by_cases hm : m ≤ n
      · have hm' : m ≤ (causalPairWord leader trailer x n).length := by
          rwa [causalPairWord_length]
        rw [causalPairWord,List.take_append_of_le_length hm',ih hm]
      · have he : m = n+1 := by omega
        rw [he]
        exact List.take_of_length_le (causalPairWord_length leader trailer x (n+1)).le

/-- Agreement with a prescribed paired word is equivalent to
agreement at its replayed coordinates, even with repeated roots. -/
theorem causalPairWord_iff {I : Type*} (leader : List (Fin 2 × Fin 2) → I)
    (trailer : List (Fin 2 × Fin 2) → Fin 2 → I) (x : I → Fin 2) (w : List (Fin 2 × Fin 2)) :
    causalPairWord leader trailer x w.length = w ↔ ∀ i : Fin w.length,
      x (leader (w.take i.val)) = w[i.val].1 ∧
      x (trailer (w.take i.val) w[i.val].1) = w[i.val].2 := by
  constructor
  · intro h i
    have htake (n : ℕ) (hn : n ≤ w.length) : causalPairWord leader trailer x n = w.take n := by
      rw [← causalPairWord_take leader trailer x w.length n hn,h]
    have H := htake (i.val+1) i.isLt
    rw [causalPairWord,htake i.val i.isLt.le,List.take_succ_eq_append_getElem i.isLt] at H
    have he := List.singleton_inj.mp (List.append_cancel_left H)
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    change x (leader (w.take i.val)) = w[i.val].1 at he₁
    change x (trailer (w.take i.val) (x (leader (w.take i.val)))) = w[i.val].2 at he₂
    exact ⟨he₁,by rwa [he₁] at he₂⟩
  · intro h
    have he (n : ℕ) (hn : n ≤ w.length) : causalPairWord leader trailer x n = w.take n := by
      induction n with
      | zero => rfl
      | succ n ih =>
          have hn' : n < w.length := hn
          have hp := h ⟨n,hn'⟩
          rw [causalPairWord,ih hn'.le,List.take_succ_eq_append_getElem hn']
          change w.take n++[(x (leader (w.take n)),x (trailer (w.take n) (x (leader (w.take n)))))] = _
          rw [hp.1,hp.2]
    exact (he w.length le_rfl).trans List.take_length

/-- A prescribed paired word with distinct queried roots has
the cylinder mass of two fresh independent bits per round. -/
theorem causalPairWord_uniform {I : Type*} [DecidableEq I] (leader : List (Fin 2 × Fin 2) → I)
    (trailer : List (Fin 2 × Fin 2) → Fin 2 → I) (w : List (Fin 2 × Fin 2))
    (h : Function.Injective (Sum.elim (fun i : Fin w.length => leader (w.take i.val))
      (fun i : Fin w.length => trailer (w.take i.val) w[i.val].1))) :
    fairRootLaw I {x | causalPairWord leader trailer x w.length = w} =
      ((2 : ℝ≥0∞)⁻¹)^(2*w.length) := by
  let A := Sum.elim (fun i : Fin w.length => leader (w.take i.val))
    (fun i : Fin w.length => trailer (w.take i.val) w[i.val].1)
  let v := Sum.elim (fun i : Fin w.length => w[i.val].1) (fun i : Fin w.length => w[i.val].2)
  have he : {x | causalPairWord leader trailer x w.length = w} = {x | ∀ i, x (A i) = v i} := by
    ext x
    rw [Set.mem_ofPred_eq,causalPairWord_iff]
    constructor
    · intro H i
      cases i with
      | inl j => exact (H j).1
      | inr j => exact (H j).2
    · exact fun H i => ⟨H (.inl i),H (.inr i)⟩
  rw [he]
  simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using fairRoot_injective_mass A v h

/-- The addresses observed during a prescribed finite paired
read, with one index for each leader and trailer query. -/
def causalPairQueries {I : Type*} (leader : List (Fin 2 × Fin 2) → I)
    (trailer : List (Fin 2 × Fin 2) → Fin 2 → I) (w : List (Fin 2 × Fin 2)) :
    Fin w.length ⊕ Fin w.length → I :=
  Sum.elim (fun i => leader (w.take i.val)) (fun i => trailer (w.take i.val) w[i.val].1)

/-- Values prescribed by each of the two reads of a history round. -/
def causalPairQueryValues (w : List (Fin 2 × Fin 2)) : Fin w.length ⊕ Fin w.length → Fin 2 :=
  Sum.elim (fun i => w[i.val].1) (fun i => w[i.val].2)

/-- A prescribed history is exactly its combined leader and trailer root cylinder. -/
theorem causalPairWord_eq_queries {I : Type*} (leader : List (Fin 2 × Fin 2) → I)
    (trailer : List (Fin 2 × Fin 2) → Fin 2 → I) (w : List (Fin 2 × Fin 2)) (x : I → Fin 2) :
    causalPairWord leader trailer x w.length = w ↔
      ∀ i, x (causalPairQueries leader trailer w i) = causalPairQueryValues w i := by
  rw [causalPairWord_iff]
  constructor
  · intro h i
    cases i with
    | inl j => exact (h j).1
    | inr j => exact (h j).2
  · exact fun h i => ⟨h (.inl i),h (.inr i)⟩

/-- Fixing the past paired words of two simultaneous readers
preserves the uniform law of their jointly unused roots. Shared
coordinates in the two past words may occur twice. -/
theorem causalPairWord_joint_unused_mass {I : Type*} [DecidableEq I]
    {J : Type*} [Fintype J] (L₀ L₁ : List (Fin 2 × Fin 2) → I)
    (T₀ T₁ : List (Fin 2 × Fin 2) → Fin 2 → I) (w₀ w₁ : List (Fin 2 × Fin 2))
    (a : J → I) (v : J → Fin 2) (ha : Function.Injective a)
    (h₀ : ∀ i j, causalPairQueries L₀ T₀ w₀ i ≠ a j)
    (h₁ : ∀ i j, causalPairQueries L₁ T₁ w₁ i ≠ a j) :
    let P : Set (I → Fin 2) := {x | causalPairWord L₀ T₀ x w₀.length = w₀ ∧
      causalPairWord L₁ T₁ x w₁.length = w₁}
    fairRootLaw I (P ∩ {x | ∀ j, x (a j) = v j}) =
      fairRootLaw I P*((2 : ℝ≥0∞)⁻¹)^Fintype.card J := by
  intro P
  let Q := Sum.elim (causalPairQueries L₀ T₀ w₀) (causalPairQueries L₁ T₁ w₁)
  let U := Sum.elim (causalPairQueryValues w₀) (causalPairQueryValues w₁)
  have hP : P = {x | ∀ i, x (Q i) = U i} := by
    ext x
    change (causalPairWord L₀ T₀ x w₀.length = w₀ ∧ causalPairWord L₁ T₁ x w₁.length = w₁) ↔ _
    rw [causalPairWord_eq_queries,causalPairWord_eq_queries]
    constructor
    · rintro ⟨h,h'⟩ (i|i)
      · exact h i
      · exact h' i
    · exact fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  rw [hP]
  have he : {x : I → Fin 2 | ∀ i, x (Q i) = U i} ∩ {x | ∀ j, x (a j) = v j} =
      {x | (∀ i, x (Q i) = U i) ∧ (∀ j, x (a j) = v j)} := rfl
  rw [he]
  exact fairRoot_query_mass Q a U v ha (fun i j => by cases i with
    | inl i => exact h₀ i j
    | inr i => exact h₁ i j)

end Agafonov.Algthermo.Heads
