import Agafonov.Becher.A2Statements
import Agafonov.Becher.Bch54AcceptedRecords
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Aligned normality and finite information-lossless records

Becher and Heiber, TCS 477 (2013), §§2.1–2.2, items D1, D3,
U1 and U2. Finite records compare all finite inputs, and only reachable
states inherit the injection property.
-/

namespace Agafonov.Becher.A2

open Filter Topology
open scoped ENNReal BigOperators

/-- D1: use the existing weighted sliding/aligned equivalence. -/
theorem alignedNormalityStatement_holds : alignedNormalityStatement := by
  intro a ha x
  have ha' : 0 < a := by omega
  constructor
  · intro hx r hr u
    have hw : 0 < (List.ofFn u).length := by
      rw [List.length_ofFn]
      exact hr
    simpa only [List.length_ofFn] using
      (IsNormal.stepBlockFrequency_tendsto ha' hx (List.ofFn u) hw 0)
  · intro hx
    apply (isWeightedNormal_uniform_iff ha' x).mp
    apply (isWeightedNormal_iff_blocking (LetterDistribution.uniform a ha') x).mpr
    intro w hw
    have hh := hx w.length hw (fun i : Fin w.length => w.get i)
    have he : List.ofFn (fun i : Fin w.length => w.get i) = w := by simp
    rw [he] at hh
    simpa only [LetterDistribution.uniform_wordMass] using hh

/-- D3: cancel a common access word from equal records. -/
theorem reachableRecordStatement_holds : reachableRecordStatement := by
  intro a b d q _ha _hb _hd C hC p hp u v he
  obtain ⟨w,hw⟩ := hp
  have hs : (C.runFrom C.start w).1 = p := hw
  have hh : C.record (w ++ u) = C.record (w ++ v) := by
    change C.runFrom C.start (w ++ u) = C.runFrom C.start (w ++ v)
    rw [C.runFrom_append, C.runFrom_append, hs, he]
  exact (List.append_right_inj w).mp (hC hh)

/-- A fixed number of base-b symbols suffices to enumerate the state
space, including a zero-symbol tag for a singleton state space. -/
private theorem tag_card_bound (b q : ℕ) (hb : 2 ≤ b) (hq : 0 < q) :
    q ≤ b ^ ⌈Real.logb (b : ℝ) (q : ℝ)⌉₊ := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : Real.logb (b : ℝ) (q : ℝ) ≤
      (⌈Real.logb (b : ℝ) (q : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hh := (Real.logb_le_iff_le_rpow hb' hq').mp hc
  rw [Real.rpow_natCast] at hh
  exact_mod_cast hh

/-- U1: fixed-width state tags, followed by the payload. -/
theorem finalStateTagStatement_holds : finalStateTagStatement := by
  classical
  intro a b q _ha hb C hC
  have hq : 0 < q := by
    have hs := C.start.isLt
    omega
  let H := ⌈Real.logb (b : ℝ) (q : ℝ)⌉₊
  have hcard : q ≤ Fintype.card (Fin H → Fin b) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact tag_card_bound b q hb hq
  let e := Fintype.equivFin (Fin H → Fin b)
  let tag : Fin q → List (Fin b) :=
    fun p => List.ofFn (e.symm (Fin.castLE hcard p))
  have hlen (p : Fin q) : (tag p).length = H := by
    change (List.ofFn (e.symm (Fin.castLE hcard p))).length = H
    exact List.length_ofFn
  have hinj : Function.Injective tag := by
    intro p r he
    have hv : e.symm (Fin.castLE hcard p) = e.symm (Fin.castLE hcard r) := by
      funext i
      have hh := congrArg (fun w : List (Fin b) => w[i.val]?) he
      change (List.ofFn (e.symm (Fin.castLE hcard p)))[i.val]? =
        (List.ofFn (e.symm (Fin.castLE hcard r)))[i.val]? at hh
      simp only [List.getElem?_ofFn, dif_pos i.isLt] at hh
      exact Option.some.inj hh
    have hcast := e.symm.injective hv
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card (Fin H → Fin b)) => z.val) hcast)
  refine ⟨tag,hinj,hlen,?_,?_⟩
  · intro u v he
    have ht := congrArg (List.take H) he
    change (tag (C.endState u) ++ C.output u 0).take H =
      (tag (C.endState v) ++ C.output v 0).take H at ht
    rw [List.take_left' (hlen _), List.take_left' (hlen _)] at ht
    have hs := hinj ht
    have ho : C.output u 0 = C.output v 0 := by
      change tag (C.endState u) ++ C.output u 0 =
        tag (C.endState v) ++ C.output v 0 at he
      rw [hs] at he
      exact (List.append_right_inj (tag (C.endState v))).mp he
    apply hC
    apply Prod.ext
    · exact hs
    · funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact ho
  · intro u
    rw [List.length_append, hlen, Nat.add_comm]

private theorem component_le_total {a b d q : ℕ} (C : SequentialTable a b d q)
    (u : List (Fin a)) (i : Fin d) : (C.output u i).length ≤ C.totalLength u := by
  unfold SequentialTable.totalLength
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (C.output u j).length)
    (Finset.mem_univ i)

/-- U2: bounded total length would inject arbitrarily many distinct
prefixes into a finite state/vector-of-short-words record alphabet. -/
theorem losslessProductiveStatement_holds : losslessProductiveStatement := by
  classical
  intro a b d q _ha _hb _hd C hC x N
  by_contra hn
  have hlt (n : ℕ) : C.totalLength (prefixList x n) < N :=
    Nat.lt_of_not_ge (fun h => hn ⟨n,h⟩)
  let R := Fin q × (Fin d → ShortWords b N)
  let encode : Fin (Fintype.card R + 1) → R := fun t =>
    (C.endState (prefixList x t.val),
      fun i => encodeShortOutput ⟨C.output (prefixList x t.val) i,
        (component_le_total C (prefixList x t.val) i).trans_lt (hlt t.val)⟩)
  have hinj : Function.Injective encode := by
    intro s t he
    have hs : C.endState (prefixList x s.val) = C.endState (prefixList x t.val) :=
      congrArg (fun r : R => r.1) he
    have ho (i : Fin d) : C.output (prefixList x s.val) i =
        C.output (prefixList x t.val) i := by
      have hh := congrFun (congrArg Prod.snd he) i
      change encodeShortOutput (b := b) (N := N)
          ⟨C.output (prefixList x s.val) i,
            (component_le_total C (prefixList x s.val) i).trans_lt (hlt s.val)⟩ =
        encodeShortOutput
          ⟨C.output (prefixList x t.val) i,
            (component_le_total C (prefixList x t.val) i).trans_lt (hlt t.val)⟩ at hh
      exact congrArg Subtype.val (encodeShortOutput_injective hh)
    have hr : C.record (prefixList x s.val) = C.record (prefixList x t.val) :=
      Prod.ext hs (funext ho)
    have hw := hC hr
    have hlen := congrArg List.length hw
    simp only [prefix_length] at hlen
    exact Fin.ext hlen
  have hc := Fintype.card_le_of_injective encode hinj
  simp only [Fintype.card_fin] at hc
  omega

end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.alignedNormalityStatement_holds
#print axioms Agafonov.Becher.A2.reachableRecordStatement_holds
#print axioms Agafonov.Becher.A2.finalStateTagStatement_holds
#print axioms Agafonov.Becher.A2.losslessProductiveStatement_holds
