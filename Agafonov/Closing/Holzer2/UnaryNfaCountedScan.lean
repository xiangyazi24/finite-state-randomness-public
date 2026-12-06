module
public import Agafonov.Closing.Holzer2.UnaryNfaScanProgram
@[expose] public section

/-!
# Checking the exact count of a streaming pass

Immerman, *Nondeterministic Space Is Closed Under Complementation*,
Theorem 1. The stored previous count serves as a certificate that every
reachable vertex was marked.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

def unaryNfaCheckCount {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (tally expected : Fin m) (bit : Bool) : HeadProg K Bool :=
  headBind ((RCond.eq tally expected).compile L) fun ok =>
    if ok then .ret bit else .fail

private theorem unaryNfaCheckCount_iff {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    {w : List Bool} (tally expected : Fin m) (bit : Bool)
    {a : Fin m → ℕ} {p q : HeadPos K w.length} {result : Bool} (hp : RInv L p a) :
    HeadExec w (unaryNfaCheckCount L tally expected bit) p result q ↔
      a tally = a expected ∧ result = bit ∧ q = p := by
  unfold unaryNfaCheckCount
  rw [headExec_bind_iff]
  have hc := transfer_cond L w (.eq tally expected) hp
  constructor
  · rintro ⟨flag, x, hx, hq⟩
    obtain ⟨hpos, hh⟩ := hc.2 flag x hx
    subst x
    change (flag = true ↔ a tally = a expected) at hh
    cases flag with
    | false =>
        change HeadExec w .fail p result q at hq
        exact (headExec_fail_false hq).elim
    | true =>
        change HeadExec w (.ret bit) p result q at hq
        obtain ⟨hr, hpos⟩ := (HeadRoundProof.execRet w p q bit result).mp hq
        exact ⟨hh.mp rfl, hr, hpos⟩
  · rintro ⟨he, hresult, hq⟩
    subst result
    subst q
    obtain ⟨flag, x, hx⟩ := hc.1
    obtain ⟨hxpos, hh⟩ := hc.2 flag x hx
    subst x
    change (flag = true ↔ a tally = a expected) at hh
    have htrue := hh.mpr he
    subst flag
    exact ⟨true, p, hx, .ret bit p⟩

/-- Visit every vertex and return only after checking the marked count
against the previous layer's exact count (Immerman, Theorem 1). -/
def unaryNfaCountedScan {K m d : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) (expected : Fin m)
    (edgeTest queryTest : HeadProg K Bool) : HeadProg K Bool :=
  headBind (unaryNfaScanProgram L R edgeTest queryTest) (unaryNfaCheckCount L R.marked expected)

/-- A count-checked pass has exactly the query outcome of the bounded
reachability layer, and preserves all registers outside its frame. -/
theorem unaryNfaCountedScan_returns {K m d N : ℕ} (L : UniformRegLayout K d (m + 2))
    (R : UnaryNfaScanRegisters m) (expected : Fin m)
    (hframe : ∀ {a b}, UnaryNfaScanFrame R a b → b expected = a expected)
    {w : List Bool} {edge : Fin N → Fin N → Bool} {query : Fin N → Bool}
    {edgeTest queryTest : HeadProg K Bool} {Allowed : (Fin m → ℕ) → Prop}
    (het : UnaryNfaPathEdgeSpecAt L R.path w edge edgeTest Allowed)
    (hqt : UnaryNfaScanQuerySpecAt L R w query queryTest Allowed)
    (hstable : ∀ {a b}, UnaryNfaScanFrame R a b → Allowed a → Allowed b)
    {a : Fin m → ℕ} (hallowed : Allowed a) {p : HeadPos K w.length}
    (start : Fin N) (hp : RInv L p a)
    (hsource : a R.path.source = start.val) (hlimit : a R.path.limit = N)
    (hexpected : a expected = reachableCount edge start (a R.path.length)) :
    TransferReturns w (unaryNfaCountedScan L R expected edgeTest queryTest) p
      (fun bit q => ∃ b, RInv L q b ∧ UnaryNfaScanFrame R a b ∧
        ReachMarkScan edge start (a R.path.length) query N (a expected) bit) := by
  constructor
  · obtain ⟨hit, hmark⟩ := reachMarkScan_complete edge start (a R.path.length) query N le_rfl
    change ReachMarkScan edge start (a R.path.length) query N
      (reachableCount edge start (a R.path.length)) hit at hmark
    rw [← hexpected] at hmark
    obtain ⟨q, b, hq, hb, hf, _, hcount⟩ :=
      unaryNfaScanProgram_completeAt L R het hqt hstable hallowed start hp hsource hlimit hmark
    have hc := (unaryNfaCheckCount_iff L R.marked expected hit
      (q := q) (result := hit) hb).mpr ⟨hcount.trans (hframe hf).symm, rfl, rfl⟩
    exact ⟨hit, q, .bind hq hc⟩
  · intro result q hq
    unfold unaryNfaCountedScan at hq
    obtain ⟨bit, x, hx, hcheck⟩ := (headExec_bind_iff w _ _ _ _ _).mp hq
    obtain ⟨b, hb, hf, _, hs⟩ :=
      unaryNfaScanProgram_soundAt L R het hqt hstable hallowed start hp hsource hlimit hx
    obtain ⟨he, rfl, rfl⟩ := (unaryNfaCheckCount_iff L R.marked expected bit hb).mp hcheck
    rw [he, hframe hf] at hs
    exact ⟨b, hb, hf, hs⟩


end Agafonov.Closing.Holzer2
