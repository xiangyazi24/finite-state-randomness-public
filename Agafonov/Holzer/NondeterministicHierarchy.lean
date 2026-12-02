import Agafonov.Holzer.HierarchyProof
import Agafonov.Holzer.UnaryOneHead

/-!
# The nondeterministic hierarchy for two-way heads

Holzer, Theorem 17(2), and Monien, Theorem 1. The unary two-head
power-of-two witness separates the first two nondeterministic classes
because one head still recognizes only regular languages. The general
argument assembles the unary space separation and the three padding
properties of Monien's Lemmas 1–4. The padding properties and the
fixed-head unary lower bounds remain hypotheses in that argument.
-/

namespace Agafonov.Holzer

private theorem comap_class {α β : Type} [Finite α] [Nonempty α]
    (f : α → β) {k : ℕ} {det : Bool} {L : Set (List β)}
    (h : L ∈ HolzerUniformClass β k det false) :
    {w : List α | w.map f ∈ L} ∈ HolzerUniformClass α k det false := by
  obtain ⟨_, _, hk, q, M, hd, _, hl⟩ := h
  refine ⟨inferInstance, inferInstance, hk, q, holzerComap f M,
    fun hdet => holzerComap_det f M (hd hdet), (fun hfalse => by cases hfalse), ?_⟩
  ext w
  change HolzerUniformAccepts (holzerComap f M) w ↔ w.map f ∈ L
  rw [← hl]
  exact holzerComap_accepts f M w

/-- The first nondeterministic step of Theorem 17, lifted from a unary
witness by restriction to one letter for the lower bound. -/
private theorem lift_nondeterministic_witness (α : Type) [Finite α] [Nonempty α]
    {k : ℕ} {U : Set (List (Fin 1))}
    (hlarge : U ∈ HolzerUniformClass (Fin 1) (k + 1) false false)
    (hnot : U ∉ HolzerUniformClass (Fin 1) k false false) :
    HolzerProperInclusion (HolzerUniformClass α k false false)
      (HolzerUniformClass α (k + 1) false false) := by
  let f : α → Fin 1 := fun _ => 0
  let g : Fin 1 → α := fun _ => Classical.choice (inferInstance : Nonempty α)
  refine ⟨holzerUniform_twoWay_mono false (Nat.le_succ k), _, comap_class f hlarge, ?_⟩
  intro h
  apply hnot
  have hr := comap_class g h
  have he : {w : List (Fin 1) | (w.map g).map f ∈ U} = U := by
    ext w
    change ((w.map g).map f ∈ U) ↔ w ∈ U
    rw [List.map_map]
    have hf : f ∘ g = id := funext fun _ => Subsingleton.elim _ _
    rw [hf, List.map_id]
  rw [← he]
  exact hr

/-- Theorem 17(2) at one head, on every finite nonempty alphabet. -/
theorem holzerNondeterministicHierarchy_one (α : Type) [Finite α] [Nonempty α] :
    HolzerProperInclusion (HolzerUniformClass α 1 false false)
      (HolzerUniformClass α 2 false false) := by
  apply lift_nondeterministic_witness α (U := pow2Lang)
  · obtain ⟨hf, hn, hk, q, M, _, hw, hl⟩ := pow2Lang_mem
    exact ⟨hf, hn, hk, q, M, (fun h => by cases h), hw, hl⟩
  · rw [(HolzerTheoremFiveRegularStatement_holds (Fin 1) inferInstance ⟨0⟩).1 false false]
    exact pow2Lang_not_regular

/-- Monien's padding `T_b` sends unary length `2^r` to `2^(b*r)`.
Only the power-of-two part of the source language enters the image. -/
def holzerUnaryPad (b : ℕ) (L : Set (List (Fin 1))) : Set (List (Fin 1)) :=
  {w | ∃ r : ℕ, List.replicate (2^r) 0 ∈ L ∧ w = List.replicate (2^(b*r)) 0}

private abbrev UnaryNFA (k : ℕ) := HolzerUniformClass (Fin 1) k false false

/-- Monien's proof of Theorem 1, as used in Holzer Theorem 17(2).
For the class of unary logspace languages supported on powers of two,
the four explicit hypotheses are Monien's Lemmas 1–4 respectively.
The proof iterates the one-extra-head compression under an assumed
collapse and then removes the remaining padding. -/
theorem holzerNondeterministicHierarchy_of_padding
    (S : Set (Set (List (Fin 1))))
    (hstrict : ∀ k : ℕ, 0 < k → ∃ L ∈ S, L ∉ UnaryNFA k)
    (hpad : ∀ L ∈ S, ∀ b₀ : ℕ, ∃ b, b₀ ≤ b ∧ holzerUnaryPad b L ∈ UnaryNFA 3)
    (hunpad : ∀ L ∈ S, ∀ b j : ℕ, 2 ≤ b → 2 ≤ j →
      holzerUnaryPad b L ∈ UnaryNFA j → L ∈ UnaryNFA (b * j))
    (hcompress : ∀ L ∈ S, ∀ b j : ℕ, 2 ≤ j → j < b →
      holzerUnaryPad (b + 1) L ∈ UnaryNFA j → holzerUnaryPad b L ∈ UnaryNFA (j + 1))
    (α : Type) [Finite α] [Nonempty α] (k : ℕ) (hk : 0 < k) :
    HolzerProperInclusion (HolzerUniformClass α k false false)
      (HolzerUniformClass α (k + 1) false false) := by
  by_cases hsmall : k = 1
  · subst k
    exact holzerNondeterministicHierarchy_one α
  have htwo : 2 ≤ k := by omega
  have hexists : ∃ L, L ∈ UnaryNFA (k + 1) ∧ L ∉ UnaryNFA k := by
    by_contra hn
    have hcollapse : UnaryNFA (k + 1) ⊆ UnaryNFA k := by
      intro L hL
      by_contra h
      exact hn ⟨L,hL,h⟩
    obtain ⟨L, hL, hnot⟩ := hstrict ((k+1)*k) (Nat.mul_pos (Nat.succ_pos k) hk)
    obtain ⟨b, hb, hB⟩ := hpad L hL (k+1)
    have hB' : holzerUnaryPad b L ∈ UnaryNFA k :=
      hcollapse (holzerUniform_twoWay_mono false (by omega : 3 ≤ k+1) hB)
    have hdown (d : ℕ) :
        holzerUnaryPad (k+1+d) L ∈ UnaryNFA k → holzerUnaryPad (k+1) L ∈ UnaryNFA k := by
      induction d with
      | zero => exact id
      | succ d ih =>
        intro h
        exact ih (hcollapse (hcompress L hL (k+1+d) k htwo (by omega) h))
    have hb' : k + 1 + (b - (k + 1)) = b := by omega
    have hp : holzerUnaryPad (k + 1) L ∈ UnaryNFA k :=
      hdown (b-(k+1)) (hb'.symm ▸ hB')
    exact hnot (hunpad L hL (k+1) k (by omega) htwo hp)
  obtain ⟨L, hL, hnot⟩ := hexists
  exact lift_nondeterministic_witness α hL hnot

#print axioms holzerNondeterministicHierarchy_one
#print axioms holzerNondeterministicHierarchy_of_padding

end Agafonov.Holzer
