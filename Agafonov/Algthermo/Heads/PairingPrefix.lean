module
public import Agafonov.Algthermo.Heads.PairingTape
@[expose] public section

/-!
# Prefix determination of internal pairs

In the three-head separation (§7.2), every pair lying wholly before
an aligned cutoff is determined by the two flag prefixes. Copies at
single-endpoint cells may depend on later flags, so the lemma concerns
pair metadata used to describe the conditional prefix law.
-/

namespace Agafonov.Algthermo.Heads

/-- While both cursor positions remain below the cutoff, two streams
with equal flag prefixes have identical pairing metadata. -/
theorem pairingRun_prefix_eq (A B A' B' : ℕ → Fin 2) (N j : ℕ)
    (hA : ∀ i < N, A i = A' i) (hB : ∀ i < N, B i = B' i)
    (hfirst : (pairingRun A B j).1 < N) (hsecond : (pairingRun A B j).2.1 < N) :
    pairingRun A B j = pairingRun A' B' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hj := Nat.le_succ j
    have ha : (pairingRun A B j).1 < N :=
      (pairingFirst_mono A B hj).trans_lt hfirst
    have hb : (pairingRun A B j).2.1 < N :=
      (pairingSecond_mono A B hj).trans_lt hsecond
    rw [pairingRun, pairingRun, ← ih ha hb, hA _ ha, hB _ hb]

/-- The rounds producing pairs wholly before a cutoff and their complete
post-round cursor and rank data are invariant under changing later flags. -/
theorem pairingInternal_prefix_eq (A B A' B' : ℕ → Fin 2) (N j : ℕ)
    (hA : ∀ i < N, A i = A' i) (hB : ∀ i < N, B i = B' i)
    (hfirst : (pairingRun A B (j+1)).1 < N) (hsecond : (pairingRun A B (j+1)).2.1 < N) :
    (pairingSync A B j ↔ pairingSync A' B' j) ∧
      pairingRun A B (j+1) = pairingRun A' B' (j+1) := by
  have ha := (pairingFirst_mono A B (Nat.le_succ j)).trans_lt hfirst
  have hb := (pairingSecond_mono A B (Nat.le_succ j)).trans_lt hsecond
  have he := pairingRun_prefix_eq A B A' B' N j hA hB ha hb
  refine ⟨?_, pairingRun_prefix_eq A B A' B' N (j+1) hA hB hfirst hsecond⟩
  unfold pairingSync
  rw [hA _ ha, hB _ hb]
  change A' (pairingRun A B j).1 = B' (pairingRun A B j).2.1 ↔ _
  rw [he]

end Agafonov.Algthermo.Heads
