module
public import Agafonov.Algthermo.Heads.BlindNoisyWordLaw
public import Agafonov.Algthermo.Heads.BlindPrefixTests
public import Agafonov.Algthermo.Heads.BlindTargetWrite
@[expose] public section

/-!
# Identifying the actual stage target with its causal law

In the restricted blind separator (§2.3), random bits determine
a raw guarded schedule. Neutrality and pre-read locality ensure
that the actual writes have the same distribution as the causal
emission rule evaluated on the already written target prefix.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

/-- The candidate source map is identical on the raw and the
guarded written target. -/
theorem blindTargetSourceAt_written (raw src : ℕ → Fin 2) (m t : ℕ)
    (permit : List (Fin 2) → ℕ → Bool) :
    blindTargetSourceAt (blindTargetWrite raw src m permit) m t = blindTargetSourceAt raw m t := by
  have hcenter (i : ℕ) : blindVirtualCenter (blindTargetWrite raw src m permit) i = blindVirtualCenter raw i := by
    unfold blindVirtualCenter blindSlotSource
    rw [blindTargetWrite_toggle_eq raw src m permit]
  simp only [blindTargetSourceAt,blindTargetWrite_guard_eq,hcenter]

/-- The optional bit requested from the source, computed from
the target prefix and the prescribed finite behavioral test. -/
def blindTargetChoice (src : ℕ → Fin 2) (m : ℕ) (permit : List (Fin 2) → ℕ → Bool)
    (w : List (Fin 2)) : Option (Fin 2) :=
  if permit w w.length then (blindTargetSourceAt (blindWordTape w) m w.length).map src else none

/-- The written target from a raw bit and one copy coin per
time agrees exactly with the prefix-driven noisy experiment. -/
theorem blindTargetWrite_causalWord (src : ℕ → Fin 2) (m : ℕ)
    (permit : List (Fin 2) → ℕ → Bool) (input : ℕ → Bool × Fin 2) (n : ℕ) :
    let raw := fun i => (input i).2
    let allow := fun w i => permit w i && (input i).1
    prefixList (blindTargetWrite raw src m allow) n =
      causalEmitWord (blindNoisyStep (blindTargetChoice src m permit)) input n := by
  intro raw allow
  let x := blindTargetWrite raw src m allow
  change prefixList x n = _
  induction n with
  | zero => exact prefix_zero _
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc',causalEmitWord,← ih]
      apply congrArg (fun b => prefixList x n++[b])
      let w := prefixList x n
      let u := blindReplayLeader (blindTargetSourceAt raw m) allow raw src n
      have hw : w.length = n := prefix_length _ _
      have hx : prefixList x w.length = w := by rw [hw]
      have hu : u = w := (blindTargetWrite_prefix raw src m allow n).symm
      have hr : blindTargetSourceAt (blindWordTape w) m n = blindTargetSourceAt raw m n :=
        (blindTargetSourceAt_prefix_eq _ x m n (fun t ht => blindWordTape_eq_of_prefix w x hx t (by rwa [hw]))).trans
          (blindTargetSourceAt_written raw src m n allow)
      change (if allow u n then (blindTargetSourceAt raw m n).elim (raw n) src else raw n) =
        blindNoisyStep (blindTargetChoice src m permit) w (input n)
      unfold allow blindNoisyStep blindTargetChoice
      rw [hu,hw,hr]
      cases permit w n <;> cases (input n).1 <;> cases blindTargetSourceAt raw m n <;>
        simp [raw]

end
end Agafonov.Algthermo.Heads
