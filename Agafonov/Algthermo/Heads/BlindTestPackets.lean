module
public import Agafonov.Algthermo.Heads.BlindTestRates
@[expose] public section

/-!
# Finite packets of blind and ordinary tests

The delayed diagonal for the restricted separator (§2.5) uses a
countable family of tests. Each packet requires only finitely
many record windows and movement tables, together with its
ordinary finite-word tests.
-/

namespace Agafonov.Algthermo.Heads

open Agafonov Algthermo

noncomputable section

/-- A finite-word ordinary test or a legal blind record test. -/
abbrev BlindStageTest := (List (Fin 2)) ⊕
  (Σ k : ℕ, Σ l : ℕ, {F : FeedbackTable k // SourceBlind F} × FeedbackWindow l × Fin 2)

theorem blindStageTest_countable : Countable BlindStageTest := by
  classical
  let e : FeedbackRecord ≃ Fin 2 × Fin 2 × Bool :=
    ⟨fun r => (r.trailer,r.leader,r.move),fun r => ⟨r.1,r.2.1,r.2.2⟩,
      fun r => by cases r; rfl,fun r => by rfl⟩
  let : Fintype FeedbackRecord := Fintype.ofEquiv (Fin 2 × Fin 2 × Bool) e.symm
  let : ∀ k, Fintype (FeedbackTable k) := fun _ => inferInstance
  let : ∀ l, Fintype (FeedbackWindow l) := fun _ => inferInstance
  infer_instance

/-- A single injective index places every test in some finite
packet, with the choice fixed throughout the diagonal. -/
def blindStageCode : BlindStageTest → ℕ :=
  letI := blindStageTest_countable
  letI := Encodable.ofCountable BlindStageTest
  Encodable.encode

/-- No two distinct tests have the same packet index. -/
theorem blindStageCode_injective : Function.Injective blindStageCode := by
  let := blindStageTest_countable
  let := Encodable.ofCountable BlindStageTest
  exact Encodable.encode_injective

/-- Only finitely many tests are active at each packet level. -/
theorem blindStagePacket_finite (k : ℕ) : {t | blindStageCode t ≤ k}.Finite := by
  have h : Set.Finite (Set.Iic k) := Set.finite_Iic k
  change (blindStageCode ⁻¹' Set.Iic k).Finite
  exact h.preimage (fun _ _ _ _ he => blindStageCode_injective he)

/-- The unnormalized prefix discrepancy of the indicated test. -/
def blindStageTestDiscrepancy (t : BlindStageTest) (x : ℕ → Fin 2) (n : ℕ) : ℝ :=
  match t with
  | .inl w => blindOrdinaryDiscrepancy x w n
  | .inr ⟨_,_,F,w,a⟩ => blindRecordDiscrepancy F.val w a x n

end
end Agafonov.Algthermo.Heads
