module
public import Agafonov.Algthermo.Heads.PairingDataCells
public import Agafonov.Algthermo.Heads.RootReplayCylinders
@[expose] public section

/-!
# Measurable data-root addresses of the pairing tape

A source and copy link in the adaptive three-head separation (§7)
is decided by finitely many flags at the two prescribed endpoints.
Consequently a fixed data-address event and the fresh-root schedule
in a finite replay are measurable, even for an unbounded possible
partner address.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped Classical

noncomputable section

private theorem flag_pairingLink_measurable (i j : ℕ) :
    MeasurableSet {f : Fin 2 × ℕ → Fin 2 |
      pairingLink (fun n => f (0,n)) (fun n => f (1,n)) i j} := by
  let N := max i j+1
  let Q := (Finset.univ : Finset (Fin 2)).product (Finset.range N)
  apply measurableSet_of_finite_root_read Q
  intro f g h
  exact pairingLink_prefix_eq _ _ _ _ N i j (by dsimp [N]; omega) (by dsimp [N]; omega)
    (fun n hn => h (0,n) (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr hn⟩))
    (fun n hn => h (1,n) (Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr hn⟩))

private theorem flag_pairingDataAddress_measurable (j : ℕ) (a : Sum ℕ ℕ) :
    MeasurableSet {f : Fin 2 × ℕ → Fin 2 |
      pairingDataAddress (fun n => f (0,n)) (fun n => f (1,n)) j = a} := by
  cases a with
  | inl i =>
    simp only [pairingDataAddress_link]
    exact flag_pairingLink_measurable i j
  | inr k =>
    have he : {f : Fin 2 × ℕ → Fin 2 |
        pairingDataAddress (fun n => f (0,n)) (fun n => f (1,n)) j = Sum.inr k} =
        {f | j = k} ∩ (⋃ i : ℕ, {f | pairingLink (fun n => f (0,n)) (fun n => f (1,n)) i j})ᶜ := by
      ext f
      let A := fun n => f (0,n)
      let B := fun n => f (1,n)
      have hlink : (∃ i, pairingLink A B i j) ↔
          ∃ r, pairingSync A B r ∧ (pairingRun A B (r+1)).2.1 = j := by
        constructor
        · rintro ⟨i,r,hr,_,hj⟩
          exact ⟨r,hr,hj⟩
        · rintro ⟨r,hr,hj⟩
          exact ⟨(pairingRun A B (r+1)).1,r,hr,rfl,hj⟩
      simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_compl_iff,Set.mem_iUnion]
      change pairingDataAddress A B j = Sum.inr k ↔ j = k ∧ ¬ ∃ i, pairingLink A B i j
      rw [hlink]
      unfold pairingDataAddress
      split <;> simp_all
    rw [he]
    have hc : MeasurableSet {f : Fin 2 × ℕ → Fin 2 | j = k} := by
      by_cases h : j = k <;> simp [h]
    exact hc.inter (MeasurableSet.iUnion (fun i => flag_pairingLink_measurable i j)).compl

private theorem flag_pairingCell_measurable (n : ℕ) (a : Sum ℕ ℕ) :
    MeasurableSet {f : Fin 2 × ℕ → Fin 2 |
      pairingCellAddress (fun j => f (0,j)) (fun j => f (1,j)) n = some a} := by
  by_cases h₂ : n%4 = 2
  · simp only [pairingCellAddress,ite_eq_left h₂]
    by_cases h : Sum.inl (n/4) = a <;> simp [h]
  · by_cases h₃ : n%4 = 3
    · simp only [pairingCellAddress,ite_eq_right h₂,ite_eq_left h₃,Option.some.injEq]
      exact flag_pairingDataAddress_measurable (n/4) a
    · simp [pairingCellAddress,h₂,h₃]

/-- The indicator of a fresh data root in a pairing block is measurable
in the two flag streams. -/
theorem pairingFreshReplay_measurable (old : Finset ℕ) (N n : ℕ) :
    MeasurableSet {f : Fin 2 × ℕ → Fin 2 |
      freshReplayCell (pairingCellAddress (fun j => f (0,j)) (fun j => f (1,j))) old N n} := by
  let C (i : ℕ) (a : Sum ℕ ℕ) : Set (Fin 2 × ℕ → Fin 2) :=
    {f | pairingCellAddress (fun j => f (0,j)) (fun j => f (1,j)) i = some a}
  have hC : ∀ i a, MeasurableSet (C i a) := flag_pairingCell_measurable
  have he : {f : Fin 2 × ℕ → Fin 2 |
      freshReplayCell (pairingCellAddress (fun j => f (0,j)) (fun j => f (1,j))) old N n} =
      ⋃ a : Sum ℕ ℕ, C (N+n) a ∩ (⋂ i : old, (C i.val a)ᶜ) ∩
        (⋂ i : Fin n, (C (N+i.val) a)ᶜ) := by
    ext f
    simp only [freshReplayCell,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,
      Set.mem_iInter,Set.mem_compl_iff,C,Subtype.forall]
    constructor
    · rintro ⟨a,ha,h₁,h₂⟩
      exact ⟨a,⟨ha,h₁⟩,fun i => h₂ i.val i.isLt⟩
    · rintro ⟨a,⟨ha,h₁⟩,h₂⟩
      exact ⟨a,ha,h₁,fun i hi => h₂ ⟨i,hi⟩⟩
  have hm (a : Sum ℕ ℕ) : MeasurableSet
      (C (N+n) a ∩ (⋂ i : old, (C i.val a)ᶜ) ∩ (⋂ i : Fin n, (C (N+i.val) a)ᶜ)) :=
    ((hC (N+n) a).inter (MeasurableSet.iInter (fun i : old => (hC i.val a).compl))).inter
      (MeasurableSet.iInter (fun i : Fin n => (hC (N+i.val) a).compl))
  exact he.symm ▸ MeasurableSet.iUnion hm

end
end Agafonov.Algthermo.Heads
