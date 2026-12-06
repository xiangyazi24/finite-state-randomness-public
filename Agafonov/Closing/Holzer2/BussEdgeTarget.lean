module
public import Agafonov.Closing.Holzer2.BussFieldFlags
@[expose] public section

/-!
# Normalize the target of a dispatched Buss edge

Holzer (2002), Lemma 7. The header occupies the initial column of
row zero. Its neighboring edge columns are shifted down by one
before reading the target slot.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

private theorem rowEdge_tests (r c close high low : Bool) (shift : Bool)
    (h : bussRowDispatch r c close high low = .edge shift) :
    shift = r ∧ (r && c) ≠ true ∧ close ≠ true ∧ (!high || (r && low)) = true := by
  unfold bussRowDispatch at h
  split at h
  · cases h
  · rename_i hheader
    split at h
    · cases h
    · rename_i hclose
      split at h
      · rename_i hedge
        exact ⟨(BussRowDispatch.edge.inj h).symm, hheader, hclose, hedge⟩
      · cases h

private theorem bodyAction_edge_dispatch {k q : ℕ} (p phase : LayerGapConfigPhase k q)
    (col row : BussFieldMetadata) (shift : Bool)
    (h : bussBodyAction p col row = .edge phase shift) :
    bussRowDispatch row.isZero col.isZero col.allOnes col.high col.lowZero = .edge shift := by
  cases hd : bussRowDispatch row.isZero col.isZero col.allOnes col.high col.lowZero with
  | header => simp [bussBodyAction, hd] at h
  | close => simp [bussBodyAction, hd] at h
  | absent => simp [bussBodyAction, hd] at h
  | edge flag =>
    have he : (BussSymbolAction.edge p flag : BussSymbolAction k q) = .edge phase shift := by
      simpa only [bussBodyAction, hd] using h
    exact congrArg BussRowDispatch.edge (BussSymbolAction.edge.inj he).2

private theorem bodyAction_edge_target {k q : ℕ} (p phase : LayerGapConfigPhase k q)
    (col row : List Bool) (m : ℕ) (hlen : col.length = m + 1) (shift : Bool)
    (h : bussBodyAction p (bussFieldMetadata col) (bussFieldMetadata row) = .edge phase shift) :
    let c := bussLowValue col
    let v := if shift then c - 1 else c
    v < 2 ^ m ∧ c = v + shift.toNat ∧
      (if shift then !(bussFieldMetadata col).high && decide ((bussFieldMetadata col).lowValue.val = 1)
        else (bussFieldMetadata col).isZero) = decide (v = 0) := by
  let B := (2 : ℕ) ^ m
  let c := bussLowValue col
  let r := bussLowValue row
  have hB : 0 < B := Nat.two_pow_pos _
  have hc : c < 2 * B := by
    simpa only [hlen, pow_succ'] using bussLowValue_lt col
  obtain ⟨hrow, _⟩ := bussFieldMetadata_spec row
  obtain ⟨hzero, hclose, hhigh, hlow, hvalue⟩ := bussFieldMetadata_dyadic col m hlen
  have hvalue' := congrArg (fun a : Fin 3 => a.val) hvalue
  have hdispatch := bodyAction_edge_dispatch p phase _ _ shift h
  rw [hrow, hzero, hclose, hhigh, hlow] at hdispatch
  obtain ⟨hshift, hhead, hdelim, htest⟩ := rowEdge_tests _ _ _ _ _ _ hdispatch
  change shift = decide (r = 0) at hshift
  change (decide (r = 0) && decide (c = 0)) ≠ true at hhead
  change decide (c = dyadicRowStride B - 1) ≠ true at hdelim
  change (!decide (B ≤ c) || (decide (r = 0) && decide (c % B = 0))) = true at htest
  change (bussFieldMetadata col).high = decide (B ≤ c) at hhigh
  change (bussFieldMetadata col).lowValue.val = min 2 (c % B) at hvalue'
  change (if shift then c - 1 else c) < B ∧ c = (if shift then c - 1 else c) + shift.toNat ∧
    (if shift then !(bussFieldMetadata col).high && decide ((bussFieldMetadata col).lowValue.val = 1)
      else (bussFieldMetadata col).isZero) = decide ((if shift then c - 1 else c) = 0)
  cases shift with
  | false =>
    have hr : r ≠ 0 := by
      intro hz
      simp [hz] at hshift
    have hlt : c < B := by
      by_contra hn
      have hh : B ≤ c := by omega
      simp [hr, hh] at htest
    exact ⟨hlt, rfl, hzero⟩
  | true =>
    change c - 1 < B ∧ c = c - 1 + 1 ∧
      (!(bussFieldMetadata col).high && decide ((bussFieldMetadata col).lowValue.val = 1)) =
        decide (c - 1 = 0)
    have hr : r = 0 := of_decide_eq_true hshift.symm
    have hpos : 0 < c := by
      by_contra hn
      have hz : c = 0 := by omega
      simp [hr, hz] at hhead
    by_cases hh : B ≤ c
    · have hmod : c % B = 0 := by simpa [hr, hh] using htest
      have hpart : c - B < B := by omega
      have he : c = B := by
        rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt hpart] at hmod
        omega
      have hone : c - 1 ≠ 0 := by
        intro hz
        have hd : c = dyadicRowStride B - 1 := by unfold dyadicRowStride; omega
        simp [hd] at hdelim
      refine ⟨by omega, by omega, ?_⟩
      rw [hhigh, decide_eq_true hh, decide_eq_false hone]
      rfl
    · have hlt : c < B := by omega
      have hcut : min 2 c = 1 ↔ c - 1 = 0 := by omega
      refine ⟨by omega, by omega, ?_⟩
      rw [hhigh, decide_eq_false hh, hvalue', Nat.mod_eq_of_lt hlt]
      change decide (min 2 c = 1) = decide (c - 1 = 0)
      by_cases hz : c - 1 = 0
      · rw [decide_eq_true (hcut.mpr hz), decide_eq_true hz]
      · have hnot := fun h => hz (hcut.mp h)
        rw [decide_eq_false hnot, decide_eq_false hz]

/-- A dispatched edge names an in-range target. The subtraction and relay
flag agree with the numerical target used by the slot decoder. -/
theorem bussSymbolAction_edge_target {k q : ℕ} (high low residue m : ℕ)
    (col row : List Bool) (hlen : col.length = m + 1)
    (phase : LayerGapConfigPhase k q) (shift : Bool)
    (h : bussSymbolAction k q high low residue (bussFieldMetadata col) (bussFieldMetadata row) =
      .edge phase shift) :
    let c := bussLowValue col
    let v := if shift then c - 1 else c
    v < 2 ^ m ∧ c = v + shift.toNat ∧
      (if shift then !(bussFieldMetadata col).high && decide ((bussFieldMetadata col).lowValue.val = 1)
        else (bussFieldMetadata col).isZero) = decide (v = 0) := by
  unfold bussSymbolAction at h
  split at h
  · exact bodyAction_edge_target .init phase col row m hlen shift h
  · split at h
    · cases h
    · exact bodyAction_edge_target _ phase col row m hlen shift h
  · cases h
  · cases h


end Agafonov.Closing.Holzer2
