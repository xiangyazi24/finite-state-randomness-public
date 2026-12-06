module
public import Agafonov.Holzer.UniformRegToIndexed
public import Agafonov.Holzer.UniformInputRead
public import Agafonov.Holzer.HeadRadix
@[expose] public section

/-!
# Numerical calls and actual-input observations

Holzer (2002), Lemma 7 and Corollary 9. Ordinary logarithmic-space
machines can evaluate length-indexed projections on demand. This file
provides the arithmetic calls and the actual tape observations needed
by a finite-control simulation of a machine on the projected input.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer Agafonov.Holzer.Logspace

/-- A legal arithmetic execution gives a total head program with the
same numerical output state. -/
theorem completeCommand_returns {K d m : ℕ} (L : UniformRegLayout K d (m+2))
    (w : List Bool) (a b : Fin m → ℕ) (c : RCmd m)
    (h : RRun (headCap w.length d) c a b) (p : HeadPos K w.length)
    (hp : RInv L p a) :
    TransferReturns w (c.compile L) p (fun _ q => RInv L q b) :=
  transfer_of_sound L w c p hp (RRun.sound L w h)

/-- A call into a disjoint register block computes its numerical value
and preserves every user register outside the work block and destination. -/
theorem completeCall_returns {K d m r : ℕ} (L : UniformRegLayout K d (m+2))
    {g : (Fin r → ℕ) → ℕ} (P : RProg r g)
    (ρ : Fin P.m → Fin m) (hρ : Function.Injective ρ)
    (src : Fin r → Fin m) (dest : Fin m)
    (hs : ∀ i j, src i ≠ ρ j) (hd : ∀ j, dest ≠ ρ j)
    (w : List Bool) (a : Fin m → ℕ) (p : HeadPos K w.length)
    (hp : RInv L p a) (hcap : rCap (fun i => a (src i)) P.d ≤ headCap w.length d) :
    TransferReturns w ((P.call ρ src dest).compile L) p
      (fun _ q => ∃ b, RInv L q b ∧ b dest = g (fun i => a (src i)) ∧
        ∀ j, j ≠ dest → (∀ l, ρ l ≠ j) → b j = a j) := by
  have hlt (j : Fin m) : a j < headCap w.length d := by
    rw [← hp.1 j]
    exact headRegValue_bound _ _
  obtain ⟨b,hb,hout,hframe,_⟩ := P.call_run ρ hρ src dest hs hd
    (headCap w.length d) (fun i => a (src i)) hcap a hlt (fun _ => rfl)
  exact transfer_returns_weaken (completeCommand_returns L w a b _ hb p hp)
    (fun _ _ h => ⟨b,h,hout,hframe⟩)

/-- Return a bounded numerical register as a finite control value.
Only this register is consumed by the decrementing tests. -/
def completeReadTag {K d m : ℕ} (L : UniformRegLayout K d (m+2)) (i : Fin m) :
    (r : ℕ) → HeadProg K (Fin (r+1))
  | 0 => .ret 0
  | r+1 => headBind ((RCond.zero i).compile L) fun z =>
    if z then .ret 0
    else headSeq ((RCmd.dec i).compile L)
      (headBind (completeReadTag L i r) fun j => .ret j.succ)

/-- The bounded register reader uses only deterministic commands. -/
theorem completeReadTag_det {K d m : ℕ} (L : UniformRegLayout K d (m+2)) (i : Fin m) :
    ∀ r, HeadDet (completeReadTag L i r) := by
  intro r
  induction r with
  | zero => exact HeadDet.ret _
  | succ r ih =>
    unfold completeReadTag
    apply HeadDet.bind (RCond.compile_det L (.zero i))
    intro z
    cases z
    · exact headSeq_det (RCmd.compile_det L (.dec i))
        (HeadDet.bind ih (fun j => HeadDet.ret j.succ))
    · exact HeadDet.ret _

/-- A register with value at most r returns exactly that finite value;
other user registers and the zero scratch are preserved. -/
theorem completeReadTag_returns {K d m : ℕ} (L : UniformRegLayout K d (m+2))
    (i : Fin m) (w : List Bool) (r : ℕ) (a : Fin m → ℕ) (p : HeadPos K w.length)
    (hp : RInv L p a) (ha : a i ≤ r) :
    TransferReturns w (completeReadTag L i r) p
      (fun j q => j.val = a i ∧ ∃ b, RInv L q b ∧ ∀ l, l ≠ i → b l = a l) := by
  induction r generalizing a p with
  | zero =>
    exact transfer_returns_ret ⟨by omega,a,hp,fun _ _ => rfl⟩
  | succ r ih =>
    unfold completeReadTag
    refine transfer_returns_bind (transfer_cond L w (.zero i) hp) ?_
    intro z v hv
    obtain ⟨heq,hz⟩ := hv
    subst v
    cases z with
    | true =>
      have he : a i = 0 := hz.mp rfl
      exact transfer_returns_ret ⟨he.symm,a,hp,fun _ _ => rfl⟩
    | false =>
      have hpos : 0 < a i := by
        by_contra hn
        have he : a i = 0 := by omega
        exact Bool.false_ne_true (hz.mpr he)
      let b := uniformRegWrite a i (a i-1)
      have hb : RRun (headCap w.length d) (.dec i) a b := .dec i a hpos
      refine transfer_returns_bind (completeCommand_returns L w a b _ hb p hp) ?_
      intro _ u hu
      have hbi : b i = a i-1 := by simp [b,uniformRegWrite]
      refine transfer_returns_bind (ih b u hu (by omega)) ?_
      intro j q hj
      obtain ⟨hjv,c,hc,hframe⟩ := hj
      refine transfer_returns_ret ⟨?_,c,hc,?_⟩
      · change j.val + 1 = a i
        omega
      · intro l hl
        rw [hframe l hl]
        simp [b,uniformRegWrite,hl]

/-- Read the tape cell whose bounded address is stored in a register.
For an address strictly below the radix, the lowest digit head is
already at that cell. No scratch register or head motion is needed. -/
def completeReadAddress {K d m : ℕ} (L : UniformRegLayout K (d+1) (m+2)) (i : Fin m) :
    HeadProg K InputSymbol := .read (L.reg (rI i) 0)

/-- Direct addressed reads are deterministic. -/
theorem completeReadAddress_det {K d m : ℕ} (L : UniformRegLayout K (d+1) (m+2)) (i : Fin m) :
    HeadDet (completeReadAddress L i) := HeadDet.read _

/-- Every numerical in-range address reads exactly the marked tape
symbol, and the physical positions stay unchanged. -/
theorem completeReadAddress_returns {K d m : ℕ} (L : UniformRegLayout K (d+1) (m+2))
    (i : Fin m) (w : List Bool) (a : Fin m → ℕ) (p : HeadPos K w.length)
    (hp : RInv L p a) (ha : a i < w.length+2) :
    TransferReturns w (completeReadAddress L i) p
      (fun s q => q = p ∧ s = uniformPaddedRead w (a i)) := by
  have hd := headRadixValue_digit (show 0 < w.length+2 by omega)
    (fun j => p (L.reg (rI i) j)) (0 : Fin (d+1))
  change (headRegValue (L.reg (rI i)) p / (w.length+2)^0) % (w.length+2) =
    (p (L.reg (rI i) 0)).val at hd
  rw [hp.1 i,pow_zero,Nat.div_one,Nat.mod_eq_of_lt ha] at hd
  have he : p (L.reg (rI i) 0) = ⟨min (a i) (w.length+1),by omega⟩ := by
    apply Fin.ext
    change (p (L.reg (rI i) 0)).val = min (a i) (w.length+1)
    rw [← hd,Nat.min_eq_left (by omega)]
  unfold completeReadAddress
  refine transfer_returns_weaken (transfer_read w (L.reg (rI i) 0) p) ?_
  intro s q h
  rw [he] at h
  exact h

end Agafonov.Closing.Holzer3
