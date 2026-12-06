module
public import Agafonov.Holzer.UniformRegToIndexed
public import Agafonov.Holzer.UniformRegSearch
@[expose] public section

/-!
# Ordered register scans

Immerman, *Nondeterministic Space Is Closed Under Complementation*,
Theorem 1. A counter scan composes finite-state commands that may
make nondeterministic choices and fail on invalid guesses.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

def registerScanStep {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (index limit : Fin m) (body : HeadProg K Unit) (_ : Unit) :
    HeadProg K (Unit ⊕ Unit) :=
  headBind ((RCond.lt index limit).compile L) fun more =>
    if more then headSeq body (headSeq ((RCmd.inc index).compile L) (.ret (.inl ())))
    else .ret (.inr ())

/-- Scan a numerical interval while the index is below the stored
limit (Immerman, Theorem 1). -/
def boundedRegisterLoop {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (index limit : Fin m) (body : HeadProg K Unit) : HeadProg K Unit :=
  .loop inferInstance (registerScanStep L index limit body) ()

/-- A scan advances the invariant through each index and returns at
the specified limit (Immerman, Theorem 1). -/
theorem boundedRegisterLoop_returns {K m d : ℕ}
    (L : UniformRegLayout K d (m + 2)) {w : List Bool}
    (index limit : Fin m) (hne : index ≠ limit) (body : HeadProg K Unit) (N : ℕ)
    (I : ℕ → (Fin m → ℕ) → Prop)
    (hbody : ∀ (a : Fin m → ℕ) (p : HeadPos K w.length), RInv L p a →
      a limit = N → a index < N → I (a index) a →
      TransferReturns w body p (fun _ q => ∃ b, RInv L q b ∧
        b limit = N ∧ b index = a index ∧
        I (a index + 1) (uniformRegWrite b index (a index + 1))))
    {a : Fin m → ℕ} {p : HeadPos K w.length} (hp : RInv L p a)
    (hN : a limit = N) (hi : a index ≤ N) (hI : I (a index) a) :
    TransferReturns w (boundedRegisterLoop L index limit body) p
      (fun _ q => ∃ b, RInv L q b ∧ b limit = N ∧ b index = N ∧ I N b) := by
  let Pre (_ : Unit) (q : HeadPos K w.length) :=
    ∃ b, RInv L q b ∧ b limit = N ∧ b index ≤ N ∧ I (b index) b
  let rank (_ : Unit) (q : HeadPos K w.length) :=
    N - headRegValue (L.reg (rI index)) q
  let Post (_ : Unit) (q : HeadPos K w.length) :=
    ∃ b, RInv L q b ∧ b limit = N ∧ b index = N ∧ I N b
  refine transfer_returns_loop (registerScanStep L index limit body) Pre rank Post
    ?_ () p ⟨a, hp, hN, hi, hI⟩
  intro _ q ⟨b, hq, hbN, hbi, hbI⟩
  unfold registerScanStep
  refine transfer_returns_bind (transfer_cond L w (.lt index limit) hq) ?_
  intro flag x ⟨hx, hf⟩
  subst x
  change (flag = true ↔ b index < b limit) at hf
  cases flag with
  | false =>
    have he : b index = N := by
      by_contra hn
      exact Bool.false_ne_true (hf.mpr (by omega))
    refine transfer_returns_ret ⟨b, hq, hbN, he, ?_⟩
    rwa [he] at hbI
  | true =>
    have hlt : b index < N := by rw [← hbN]; exact hf.mp rfl
    refine transfer_returns_bind (hbody b q hq hbN hlt hbI) ?_
    intro _ y ⟨c, hy, hcN, hci, hcI⟩
    have hcap := headRegValue_bound (L.reg (rI limit)) y
    rw [hy.1, hcN] at hcap
    have hinc : c index + 1 < headCap w.length d := by omega
    refine transfer_returns_bind (transfer_of_sound L w (.inc index) y hy
      (RRun.sound L w (.inc index c hinc))) ?_
    intro _ z hz
    apply transfer_returns_ret
    have hzlim : uniformRegWrite c index (c index + 1) limit = N := by
      rwa [uniformRegWrite_ne _ _ hne.symm]
    have hzidx : uniformRegWrite c index (c index + 1) index = b index + 1 := by
      rw [uniformRegWrite_self, hci]
    refine ⟨⟨_, hz, hzlim, by omega, ?_⟩, ?_⟩
    · rwa [hzidx, hci]
    · change N - headRegValue (L.reg (rI index)) z <
        N - headRegValue (L.reg (rI index)) q
      rw [hq.1, hz.1, hzidx]
      omega


end Agafonov.Closing.Holzer2
