module
public import Agafonov.Holzer.AdviceTheoremTwentyFour
public import Agafonov.Holzer.UniformClosure
@[expose] public section

/-!
# Advice logspace is closed under the indexed projections

Holzer (2002), Corollary 25. By Theorem 24, logarithmic space with polynomial advice equals
polynomial-size branching programs, and these are closed under literal projections.
-/

namespace Agafonov.Holzer

open Logspace

def dagProjNode {N n b : ℕ} (P : Fin N → HolzerGapLiteral n) :
    HolzerDagNode N b → HolzerDagNode n b
  | .query i l r =>
      match P i with
      | .const bv => .relay (if bv then r else l)
      | .literal j pos => if pos then .query j l r else .query j r l
  | .split l r => .split l r
  | .relay r => .relay r
  | .accept => .accept
  | .reject => .reject

/-- Substitute a literal for every input variable of a branching program. -/
def dagProject {N n : ℕ} (P : Fin N → HolzerGapLiteral n) (B : HolzerDagProgram N) :
    HolzerDagProgram n where
  size := B.size
  start := B.start
  nodes := fun u => dagProjNode P (B.nodes u)

theorem dagProject_step {N n : ℕ} (P : Fin N → HolzerGapLiteral n) (B : HolzerDagProgram N)
    (x : Fin n → Bool) (u v : Fin B.size) :
    HolzerDagStep (dagProject P B) x u v ↔
      HolzerDagStep B (fun i => (P i).eval x) u v := by
  simp only [HolzerDagStep, dagProject]
  generalize B.nodes u = z
  cases z with
  | query i l r =>
      cases hp : P i with
      | const bv => simp [dagProjNode, hp, HolzerGapLiteral.eval]
      | literal j pos =>
          cases pos <;> cases hx : x j <;> simp [dagProjNode, hp, HolzerGapLiteral.eval, hx]
  | split l r => rfl
  | relay r => rfl
  | accept => rfl
  | reject => rfl

theorem dagProject_edge {N n : ℕ} (P : Fin N → HolzerGapLiteral n) (B : HolzerDagProgram N)
    (u v : Fin B.size) (hv : HolzerDagEdge (dagProject P B) u v) :
    HolzerDagEdge B u v := by
  simp only [HolzerDagEdge, dagProject] at hv
  unfold HolzerDagEdge
  generalize B.nodes u = z at hv ⊢
  cases z with
  | query i l r =>
      cases hp : P i with
      | const bv =>
          simp only [dagProjNode, hp] at hv
          change v = (if bv then r else l) at hv
          change v = l ∨ v = r
          split at hv
          · exact Or.inr hv
          · exact Or.inl hv
      | literal j pos =>
          cases pos
          · simp only [dagProjNode, hp] at hv
            change v = r ∨ v = l at hv
            change v = l ∨ v = r
            exact hv.symm
          · simp only [dagProjNode, hp] at hv
            exact hv
  | split l r => exact hv
  | relay r => exact hv
  | accept => exact hv
  | reject => exact hv

theorem dagProject_ordered {N n : ℕ} (P : Fin N → HolzerGapLiteral n) (B : HolzerDagProgram N)
    (hB : HolzerDagOrdered B) : HolzerDagOrdered (dagProject P B) :=
  fun u v hv => hB u v (dagProject_edge P B u v hv)

theorem dagProject_det {N n : ℕ} (P : Fin N → HolzerGapLiteral n) (B : HolzerDagProgram N)
    (hB : HolzerDagDeterministic B) : HolzerDagDeterministic (dagProject P B) := by
  intro u
  have hu := hB u
  change (match B.nodes u with | .split _ _ => False | _ => True) at hu
  dsimp only [dagProject]
  generalize B.nodes u = z at hu ⊢
  cases z with
  | query i l r =>
      cases hp : P i with
      | const bv => simp [dagProjNode, hp]
      | literal j pos => cases pos <;> simp [dagProjNode, hp]
  | split l r => exact hu
  | relay r => trivial
  | accept => trivial
  | reject => trivial

theorem dagProject_reach {N n : ℕ} (P : Fin N → HolzerGapLiteral n) (B : HolzerDagProgram N)
    (x : Fin n → Bool) (u v : Fin B.size) :
    Relation.ReflTransGen (HolzerDagStep (dagProject P B) x) u v ↔
      Relation.ReflTransGen (HolzerDagStep B (fun i => (P i).eval x)) u v := by
  constructor
  · intro hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((dagProject_step P B x _ _).mp hs)
  · intro hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih => exact ih.tail ((dagProject_step P B x _ _).mpr hs)

theorem dagProject_accepts {N n : ℕ} (P : Fin N → HolzerGapLiteral n) (B : HolzerDagProgram N)
    (x : Fin n → Bool) :
    HolzerDagAccepts (dagProject P B) x ↔ HolzerDagAccepts B (fun i => (P i).eval x) := by
  have hacc : ∀ u : Fin B.size, (dagProject P B).nodes u = .accept ↔ B.nodes u = .accept := by
    intro u
    change dagProjNode P (B.nodes u) = .accept ↔ B.nodes u = .accept
    generalize B.nodes u = z
    cases z with
    | query i l r =>
        cases hp : P i with
        | const bv => simp [dagProjNode, hp]
        | literal j pos => cases pos <;> simp [dagProjNode, hp]
    | split l r => simp [dagProjNode]
    | relay r => simp [dagProjNode]
    | accept => simp [dagProjNode]
    | reject => simp [dagProjNode]
  constructor
  · rintro ⟨v, hv, ha⟩
    exact ⟨v, (dagProject_reach P B x B.start v).mp hv, (hacc v).mp ha⟩
  · rintro ⟨v, hv, ha⟩
    exact ⟨v, (dagProject_reach P B x B.start v).mpr hv, (hacc v).mpr ha⟩

private theorem input_transport (G : (n : ℕ) → HolzerDagProgram n)
    (z : List Bool) (N : ℕ) (hN : z.length = N) (x : Fin N → Bool)
    (hx : ∀ i : Fin N, x i = z.getD i.val false) :
    HolzerDagAccepts (G N) x ↔ HolzerDagAccepts (G z.length) (HolzerBPInput z) := by
  subst N
  have : x = HolzerBPInput z := by
    funext i
    rw [hx i]
    exact (List.getElem_eq_getD (h := i.isLt) false).symm
  rw [this]

/-- Polynomial-size branching programs are closed under the indexed projections. -/
theorem holzerPolySizeBP_projectionClosed (det : Bool) :
    HolzerReductionClosed (HolzerPolySizeBPClass det) HolzerIndexedProjectionRed := by
  intro A B f hf hred hB
  obtain ⟨m, ell, _hm, _hell, ⟨D, e, _hD, hp⟩, _hv, _hd, hword⟩ := hf
  obtain ⟨G, C, d, hG, hLang⟩ := hB
  refine ⟨fun n => dagProject (holzerIndexedProjectionLiterals m ell n) (G (m n)),
    C * (D + 2) ^ d, e * d, ?_, ?_⟩
  · intro n
    have hs := hG (m n)
    refine ⟨?_, dagProject_ordered _ _ hs.2.1, fun h => dagProject_det _ _ (hs.2.2 h)⟩
    change (G (m n)).size ≤ _
    have h1 : (G (m n)).size ≤ C * (m n + 2) ^ d := hs.1
    have hq : 1 ≤ (n + 2) ^ e := Nat.pow_pos (by omega)
    have hm1 : m n ≤ D * (n + 2) ^ e :=
      le_trans (hp n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have h2 : m n + 2 ≤ (D + 2) * (n + 2) ^ e := by nlinarith
    calc (G (m n)).size ≤ C * (m n + 2) ^ d := h1
      _ ≤ C * ((D + 2) * (n + 2) ^ e) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      _ = C * (D + 2) ^ d * (n + 2) ^ (e * d) := by
          rw [mul_pow, ← pow_mul]; ring
  · intro w
    rw [hred w, hLang (f w), dagProject_accepts]
    have hz : f w = List.ofFn (fun j : Fin (m w.length) =>
        (holzerIndexedProjectionLiterals m ell w.length j).eval (HolzerBPInput w)) := hword w
    have hN : (f w).length = m w.length := by rw [hz, List.length_ofFn]
    exact (input_transport G (f w) (m w.length) hN _ (fun i =>
      (holzerProjectionWord_getD _ _ (f w) hz i).symm)).symm

/-- Logarithmic space with polynomial advice is closed under the indexed projections
(Holzer, Corollary 25). -/
theorem holzerIndexedProjectionClosedAdvice_holds : HolzerIndexedProjectionClosedAdvice := by
  intro A B f hf hred hB
  have h1 : B ∈ HolzerPolySizeBPClass true := holzerAdviceLogspaceToBP_holds true hB
  have h2 : A ∈ HolzerPolySizeBPClass true :=
    holzerPolySizeBP_projectionClosed true A B f hf hred h1
  have h3 := holzerAdviceBPToHeads_holds true h2
  rw [← HolzerTheoremTwentyFourStatement_holds.1] at *
  exact h3

/-- Holzer, Corollary 25, unconditionally. -/
theorem holzerCorollaryTwentyFive_holds :
    (HolzerAdvicePoly LogspaceL = HolzerAdvicePoly LogspaceNL ↔
      HolzerUniformClass Bool 2 false true ⊆
        HolzerAdvicePoly (HolzerUniformClass Bool 2 true false)) :=
  holzerCorollaryTwentyFive_of_theoremTwentyFour HolzerIndexedProjectionRed
    HolzerTheoremTwentyFourStatement_holds holzerLemmaSeven_holds
    holzerIndexedProjectionClosedAdvice_holds

end Agafonov.Holzer
