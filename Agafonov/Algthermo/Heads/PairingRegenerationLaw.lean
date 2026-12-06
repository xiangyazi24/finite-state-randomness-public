module
public import Agafonov.Algthermo.Heads.PairingExcursions
public import Agafonov.Algthermo.Heads.FairRootCylinders
@[expose] public section

/-!
# Fair finite laws of the pairing excursions

The synchronized steps of the three-head separation (§7.1) consume
successive pairs of unary run words in the independent flag columns.
Prescribing finitely many excursions is exactly a pair of disjoint
flag cylinders. Their product mass gives the regenerative walk law.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory Multihead
open scoped ENNReal BigOperators Classical

/-- The common flag or the positive run which ends the next excursion. -/
inductive PairingExcursion
  | equal (a : Fin 2)
  | first (n : ℕ)
  | second (n : ℕ)
  deriving DecidableEq

/-- Flags consumed from the first column. -/
def PairingExcursion.firstFlags : PairingExcursion → List (Fin 2)
  | .equal a => [a]
  | .first n => List.replicate (n+1) 1 ++ [0]
  | .second _ => [0]

/-- Flags consumed from the second column. -/
def PairingExcursion.secondFlags : PairingExcursion → List (Fin 2)
  | .equal a => [a]
  | .first _ => [0]
  | .second n => List.replicate (n+1) 1 ++ [0]

/-- Elapsed physical rounds of one excursion. -/
def PairingExcursion.rounds : PairingExcursion → ℕ
  | .equal _ => 1
  | .first n => n+2
  | .second n => n+2

private theorem prefixList_at (f : ℕ → Fin 2) (n : ℕ) {v : List (Fin 2)}
    (hv : prefixList f n = v) (i : ℕ) (hi : i < n) :
    f i = v[i]'(by rw [← hv,prefix_length]; exact hi) := by
  subst v
  simp [prefixList]

/-- The end configuration of a prescribed excursion consumes exactly
the two given flag words and adds one completed pair. -/
theorem pairingExcursion_run (A B : ℕ → Fin 2) (e : PairingExcursion)
    (hA : prefixList A e.firstFlags.length = e.firstFlags)
    (hB : prefixList B e.secondFlags.length = e.secondFlags) :
    pairingRun A B e.rounds = (e.firstFlags.length,e.secondFlags.length,1) := by
  cases e with
  | equal a =>
    have ha : A 0 = a := prefixList_at A 1 hA 0 (by decide)
    have hb : B 0 = a := prefixList_at B 1 hB 0 (by decide)
    have h : pairingSync A B 0 := ha.trans hb.symm
    exact pairingRun_sync A B 0 h
  | first n =>
    have hA' : ∀ i < n+1, A i = 1 := by
      intro i hi
      have H := prefixList_at A _ hA i (by simp [PairingExcursion.firstFlags]; omega)
      simpa [PairingExcursion.firstFlags,List.getElem_append_left,hi] using H
    have hA0 : A (n+1) = 0 := by
      have H := prefixList_at A _ hA (n+1) (by simp [PairingExcursion.firstFlags])
      simpa [PairingExcursion.firstFlags,List.getElem_append_right] using H
    have hB0 : B 0 = 0 := prefixList_at B 1 hB 0 (by decide)
    simpa [PairingExcursion.rounds,PairingExcursion.firstFlags,PairingExcursion.secondFlags]
      using (pairingExcursion_first A B (n+1) hA' hA0 hB0).2.2
  | second n =>
    have hB' : ∀ i < n+1, B i = 1 := by
      intro i hi
      have H := prefixList_at B _ hB i (by simp [PairingExcursion.secondFlags]; omega)
      simpa [PairingExcursion.secondFlags,List.getElem_append_left,hi] using H
    have hB0 : B (n+1) = 0 := by
      have H := prefixList_at B _ hB (n+1) (by simp [PairingExcursion.secondFlags])
      simpa [PairingExcursion.secondFlags,List.getElem_append_right] using H
    have hA0 : A 0 = 0 := prefixList_at A 1 hA 0 (by decide)
    simpa [PairingExcursion.rounds,PairingExcursion.firstFlags,PairingExcursion.secondFlags]
      using (pairingExcursion_second A B (n+1) hB' hB0 hA0).2.2

/-- Finite sequences of excursions give cumulative cursor positions
and one completed pair for each excursion in the sequence. -/
theorem pairingExcursions_run (A B : ℕ → Fin 2) (es : List PairingExcursion)
    (hA : prefixList A (es.flatMap PairingExcursion.firstFlags).length =
      es.flatMap PairingExcursion.firstFlags)
    (hB : prefixList B (es.flatMap PairingExcursion.secondFlags).length =
      es.flatMap PairingExcursion.secondFlags) :
    pairingRun A B (es.map PairingExcursion.rounds).sum =
      ((es.flatMap PairingExcursion.firstFlags).length,
        (es.flatMap PairingExcursion.secondFlags).length,es.length) := by
  induction es generalizing A B with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons,List.length_append,prefix_add] at hA hB
    have ha := List.append_inj hA (prefix_length _ _)
    have hb := List.append_inj hB (prefix_length _ _)
    have hstart := pairingExcursion_run A B e ha.1 hb.1
    have htail := ih _ _ ha.2 hb.2
    have hrun := pairingRun_shift A B e.rounds (es.map PairingExcursion.rounds).sum
    dsimp only at hrun
    rw [hstart,htail] at hrun
    simpa only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,
      List.length_cons,Nat.add_comm 1] using hrun

/-- The probability of a prescribed finite excursion sequence is
the product of its excursion masses. A completed equal pair has
mass one quarter, whereas a one-sided run of length `n+1` has
mass `2^(-(n+3))`. -/
theorem pairingExcursions_mass {I : Type*} [DecidableEq I] (aAddr bAddr : ℕ → I)
    (haAddr : Function.Injective aAddr) (hbAddr : Function.Injective bAddr)
    (hAddr : ∀ i j, aAddr i ≠ bAddr j) (es : List PairingExcursion) :
    let a := es.flatMap PairingExcursion.firstFlags
    let b := es.flatMap PairingExcursion.secondFlags
    let A (z : I → Fin 2) (i : ℕ) := z (aAddr i)
    let B (z : I → Fin 2) (i : ℕ) := z (bAddr i)
    (fairRootLaw I) {z |
      prefixList (A z) a.length = a ∧ prefixList (B z) b.length = b} =
      (es.map (fun e => ((2 : ℝ≥0∞)⁻¹)^(e.firstFlags.length+e.secondFlags.length))).prod := by
  intro a b A B
  let addr : Fin a.length ⊕ Fin b.length → I :=
    Sum.elim (fun i => aAddr i.val) (fun i => bAddr i.val)
  let val : Fin a.length ⊕ Fin b.length → Fin 2 :=
    Sum.elim (fun i => a[i.val]) (fun i => b[i.val])
  have hinj : Function.Injective addr := by
    intro i j h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (Fin.ext (haAddr h))
    · exact (hAddr i.val j.val h).elim
    · exact (hAddr j.val i.val h.symm).elim
    · exact congrArg Sum.inr (Fin.ext (hbAddr h))
  have he : {z | prefixList (A z) a.length = a ∧ prefixList (B z) b.length = b} =
      {z | ∀ i, z (addr i) = val i} := by
    ext z
    constructor
    · rintro ⟨ha,hb⟩ (i | i)
      · exact prefixList_at (A z) _ ha i.val i.isLt
      · exact prefixList_at (B z) _ hb i.val i.isLt
    · intro h
      constructor
      · apply List.ext_getElem (prefix_length _ _)
        intro i _ hi
        simpa only [prefixList,List.getElem_ofFn,A,addr,val,Sum.elim_inl] using h (Sum.inl ⟨i,hi⟩)
      · apply List.ext_getElem (prefix_length _ _)
        intro i _ hi
        simpa only [prefixList,List.getElem_ofFn,B,addr,val,Sum.elim_inr] using h (Sum.inr ⟨i,hi⟩)
  rw [he,fairRoot_injective_mass addr val hinj,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have hprod (xs : List PairingExcursion) :
      ((2 : ℝ≥0∞)⁻¹)^((xs.flatMap PairingExcursion.firstFlags).length+
          (xs.flatMap PairingExcursion.secondFlags).length) =
        (xs.map (fun e => ((2 : ℝ≥0∞)⁻¹)^(e.firstFlags.length+e.secondFlags.length))).prod := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      simp only [List.flatMap_cons,List.map_cons,List.prod_cons,List.length_append,← ih]
      rw [← pow_add]
      congr 1
      omega
  exact hprod es

end Agafonov.Algthermo.Heads
