module
public import Agafonov.Holzer.UnaryCT
@[expose] public section

/-!
# Finite tuple operations for structured head programs

Monien, *Two-way multihead automata over a one-letter alphabet* (1980),
Lemmas 3 and 4. A simulated simultaneous move can be implemented by
updating each represented coordinate in turn. A tuple of observations
can likewise be collected by reading one represented coordinate at a time.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

def headTuplePrefix {K n : ℕ} {σ : Type} [Fintype σ]
    (step : Fin n → σ → HeadProg K σ) :
    (m : ℕ) → m ≤ n → σ → HeadProg K σ
  | 0, _, s => .ret s
  | m + 1, hm, s =>
      headBind (headTuplePrefix step m ((Nat.le_succ m).trans hm) s)
        (step ⟨m, Nat.lt_of_succ_le hm⟩)

/-- Execute the transitions in ascending index order, threading
the finite control through them. -/
def headTupleSeq {K n : ℕ} {σ : Type} [Fintype σ]
    (step : Fin n → σ → HeadProg K σ) (s : σ) : HeadProg K σ :=
  headTuplePrefix step n le_rfl s

private theorem ct_headTuplePrefix {K n : ℕ} {σ : Type} [Fintype σ] {w : List Bool}
    (step : Fin n → σ → HeadProg K σ)
    (I : ℕ → σ → (Fin K → ℕ) → Prop)
    (hstep : ∀ (i : Fin n) (s : σ) (c : Fin K → ℕ),
      (∀ j, c j ≤ w.length + 1) → I i.val s c →
        CTr w (step i s) c (I (i.val + 1))) :
    ∀ (m : ℕ) (hm : m ≤ n) (s : σ) (c : Fin K → ℕ), I 0 s c →
      CTr w (headTuplePrefix step m hm s) c (I m) := by
  intro m
  induction m with
  | zero =>
      intro hm s c hinit
      rw [headTuplePrefix]
      exact ct_ret hinit
  | succ m ih =>
      intro hm s c hinit
      rw [headTuplePrefix]
      refine ct_bind (A := I m) (ih ((Nat.le_succ m).trans hm) s c hinit) ?_
      intro t c' hbound ht
      exact hstep ⟨m, Nat.lt_of_succ_le hm⟩ t c' hbound ht

/-- The precondition before processing index `i` is the invariant at
`i.val`, and its postcondition is the invariant at `i.val + 1`. -/
theorem ct_headTupleSeq {K n : ℕ} {σ : Type} [Fintype σ] {w : List Bool}
    (step : Fin n → σ → HeadProg K σ)
    (I : ℕ → σ → (Fin K → ℕ) → Prop)
    (hstep : ∀ (i : Fin n) (s : σ) (c : Fin K → ℕ),
      (∀ j, c j ≤ w.length + 1) → I i.val s c →
        CTr w (step i s) c (I (i.val + 1)))
    (s : σ) (c : Fin K → ℕ) (hinit : I 0 s c) :
    CTr w (headTupleSeq step s) c (I n) :=
  ct_headTuplePrefix step I hstep n le_rfl s c hinit

/-- Collect the outputs of a finite sequence of read macros
as a tuple indexed in the order in which they are read. -/
def headReadTuple {K : ℕ} {ρ : Type} [Fintype ρ] :
    {n : ℕ} → (Fin n → HeadProg K ρ) → HeadProg K (Fin n → ρ)
  | 0, _ => .ret Fin.elim0
  | n + 1, read => headBind (read 0) fun first =>
      headBind (headReadTuple (fun i : Fin n => read i.succ)) fun rest =>
        .ret (Fin.cases first rest)

/-- A family of observations that preserves a common invariant yields
the specified tuple and preserves that invariant. The invariant can
fix every physical coordinate when the reads must restore the heads. -/
theorem headReadTuple_returns {K n : ℕ} {ρ : Type} [Fintype ρ] {w : List Bool}
    (read : Fin n → HeadProg K ρ) (view : Fin n → ρ)
    (I : HeadPos K w.length → Prop)
    (hread : ∀ i u, I u →
      TransferReturns w (read i) u (fun a v => a = view i ∧ I v))
    (u : HeadPos K w.length) (hu : I u) :
    TransferReturns w (headReadTuple read) u (fun a v => a = view ∧ I v) := by
  revert read view hread u hu
  induction n with
  | zero =>
      intro read view hread u hu
      rw [headReadTuple]
      have hview : (Fin.elim0 : Fin 0 → ρ) = view := by
        funext i
        exact Fin.elim0 i
      exact transfer_returns_ret ⟨hview, hu⟩
  | succ n ih =>
      intro read view hread u hu
      rw [headReadTuple]
      refine transfer_returns_bind (hread 0 u hu) ?_
      rintro a v ⟨rfl, hv⟩
      refine transfer_returns_bind
        (ih (fun i : Fin n => read i.succ) (fun i : Fin n => view i.succ)
          (fun i => hread i.succ) v hv) ?_
      rintro b z ⟨rfl, hz⟩
      apply transfer_returns_ret
      refine ⟨?_, hz⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rw [Fin.cases_succ]


end

end Agafonov.Closing.Holzer2
