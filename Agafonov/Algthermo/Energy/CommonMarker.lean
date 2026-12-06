module
public import Agafonov.Algthermo.ReturnChannels
public import Agafonov.Algthermo.PressureWordDeficits
public import Agafonov.Algthermo.TropicalConnectingMass
public import Mathlib.Basic.Finite.Prod
@[expose] public section

/-!
# Common Boolean return markers

The common marker in §4 of *Partition functions of finite-state energies and
loss of normality* follows by taking all restricted word supports together.
There are finitely many supports, so a word can contain a representative of
each nonempty-word support and then be raised to an idempotent power.
-/

namespace Agafonov.Algthermo.Energy

open Algthermo

/-- Keep precisely the edges internal to the specified set of states. -/
def restrictEdges {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) : WeightedEdges b d := by
  classical
  exact ⟨fun i a j => if i ∈ J ∧ j ∈ J then M.weight i a j else none⟩

/-- A run in a restricted graph with its final state in the restriction
is exactly an original run whose states all stay in that restriction. -/
theorem restrictedRun_iff {b d : ℕ} (M : WeightedEdges b d)
    (J : Finset (Fin d)) (w : List (Fin b)) (q : Fin (w.length + 1) → Fin d) :
    (restrictEdges M J).Legal w q ∧ q (Fin.last w.length) ∈ J ↔
      M.Legal w q ∧ ∀ t, q t ∈ J := by
  classical
  constructor
  · rintro ⟨hlegal, hlast⟩
    have hstep (i : Fin w.length) :
        (q i.castSucc ∈ J ∧ q i.succ ∈ J) ∧
          (M.weight (q i.castSucc) (w.get i) (q i.succ)).isSome = true := by
      have hi := hlegal i
      change (if q i.castSucc ∈ J ∧ q i.succ ∈ J then
        M.weight (q i.castSucc) (w.get i) (q i.succ) else none).isSome = true at hi
      split at hi
      next h => exact ⟨h, hi⟩
      next _ => cases hi
    refine ⟨fun i => (hstep i).2, ?_⟩
    intro t
    by_cases ht : t.val < w.length
    · exact (hstep ⟨t.val, ht⟩).1.1
    · have heq : t = Fin.last w.length := Fin.ext (by
        have hlt := t.isLt
        change t.val = w.length
        omega)
      exact heq ▸ hlast
  · rintro ⟨hlegal, hstay⟩
    refine ⟨fun i => ?_, hstay _⟩
    change (if q i.castSucc ∈ J ∧ q i.succ ∈ J then
      M.weight (q i.castSucc) (w.get i) (q i.succ) else none).isSome = true
    rw [ite_eq_left ⟨hstay _, hstay _⟩]
    exact hlegal i

/-- Internal Boolean supports compose at the word boundary, including
when one of the words is empty. -/
theorem supports_append_iff {b d : ℕ} (M : WeightedEdges b d) (J : Finset (Fin d))
    (u v : List (Fin b)) (i k : Fin d) :
    M.supports J (u ++ v) i k ↔ ∃ j, M.supports J u i j ∧ M.supports J v j k := by
  let N := restrictEdges M J
  constructor
  · rintro ⟨z, hz, hstay, hz0, hzend⟩
    have hN : N.Legal (u ++ v) z :=
      ((restrictedRun_iff M J (u ++ v) z).2 ⟨hz, hstay⟩).1
    obtain ⟨p, q, hp, hq, hp0, hmeet, hqend, _⟩ := N.tropicalRun_cut u v z hN
    have hq' := (restrictedRun_iff M J v q).1 ⟨hq, hqend ▸ hstay _⟩
    have hp' := (restrictedRun_iff M J u p).1 ⟨hp, hmeet ▸ hq'.2 0⟩
    exact ⟨q 0, ⟨p, hp'.1, hp'.2, hp0.trans hz0, hmeet⟩,
      ⟨q, hq'.1, hq'.2, rfl, hqend.trans hzend⟩⟩
  · rintro ⟨_, ⟨p, hp, hpstay, hp0, hpend⟩, ⟨q, hq, hqstay, hq0, hqend⟩⟩
    have hpN : N.Legal u p := ((restrictedRun_iff M J u p).2 ⟨hp, hpstay⟩).1
    have hqN : N.Legal v q := ((restrictedRun_iff M J v q).2 ⟨hq, hqstay⟩).1
    obtain ⟨z, hz, hz0, hzend, _⟩ := N.tropicalRun_join u v p q hpN hqN
      (hpend.trans hq0.symm)
    have hz' := (restrictedRun_iff M J (u ++ v) z).1 ⟨hz, hzend ▸ hqstay _⟩
    exact ⟨z, hz'.1, hz'.2, hz0.trans hp0, hzend.trans hqend⟩

private def supportFamily {b d : ℕ} (M : WeightedEdges b d) (w : List (Fin b)) :
    Finset (Fin d) → Fin d → Fin d → Prop :=
  fun J => M.supports J w

private theorem supportFamily_append_congr {b d : ℕ} (M : WeightedEdges b d)
    {u u' v v' : List (Fin b)}
    (hu : supportFamily M u = supportFamily M u')
    (hv : supportFamily M v = supportFamily M v') :
    supportFamily M (u ++ v) = supportFamily M (u' ++ v') := by
  funext J i j
  apply propext
  change M.supports J (u ++ v) i j ↔ M.supports J (u' ++ v') i j
  rw [supports_append_iff, supports_append_iff]
  change (∃ k, supportFamily M u J i k ∧ supportFamily M v J k j) ↔
    ∃ k, supportFamily M u' J i k ∧ supportFamily M v' J k j
  rw [hu, hv]

private theorem repeatedWord_add {b : ℕ} (u : List (Fin b)) (m n : ℕ) :
    repeatedEnergyWord u (m + n) = repeatedEnergyWord u m ++ repeatedEnergyWord u n := by
  induction n with
  | zero => simp [repeatedEnergyWord]
  | succ n ih => rw [Nat.add_succ, repeatedEnergyWord, repeatedEnergyWord, ih, List.append_assoc]

private theorem exists_idempotentWordPower {b d : ℕ} (M : WeightedEdges b d)
    (w : List (Fin b)) :
    ∃ n : ℕ, 0 < n ∧
      supportFamily M (repeatedEnergyWord w n) =
        supportFamily M (repeatedEnergyWord w n ++ repeatedEnergyWord w n) := by
  classical
  let f : ℕ → Finset (Fin d) → Fin d → Fin d → Prop :=
    fun k => supportFamily M (repeatedEnergyWord w k)
  have hext (i j k : ℕ) (h : f i = f j) : f (i + k) = f (j + k) := by
    change supportFamily M (repeatedEnergyWord w (i + k)) =
      supportFamily M (repeatedEnergyWord w (j + k))
    rw [repeatedWord_add, repeatedWord_add]
    exact supportFamily_append_congr M h rfl
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have collision : ∃ k p : ℕ, 0 < p ∧ f k = f (k + p) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j-i, by omega, by simpa only [Nat.add_sub_of_le h.le] using heq⟩
    · exact ⟨j, i-j, by omega, by simpa only [Nat.add_sub_of_le h.le] using heq.symm⟩
  obtain ⟨k, p, hp, hkp⟩ := collision
  have hperiod (m : ℕ) (hm : k ≤ m) : f m = f (m + p) := by
    simpa only [show k + (m-k) = m by omega, show k+p+(m-k) = m+p by omega] using
      hext k (k+p) (m-k) hkp
  let n := (k + 1) * p
  have hn : k + 1 ≤ n := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left (k + 1) (show 1 ≤ p by omega)
  have hmul (q : ℕ) : f n = f (n + q * p) := by
    induction q with
    | zero => simp
    | succ q ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact ih.trans (hperiod _ (by omega))
  refine ⟨n, by omega, ?_⟩
  rw [← repeatedWord_add]
  exact hmul (k + 1)

/-- Every automaton over a nonempty alphabet has a nonempty word that is
idempotent and belongs to each principal ideal on every complete component. -/
theorem exists_commonReturnMarker {b d : ℕ} (hb : 0 < b) (M : WeightedEdges b d) :
    ∃ v, M.ReturnMarker v := by
  classical
  let S := {R : Finset (Fin d) → Fin d → Fin d → Prop //
    ∃ w : List (Fin b), w ≠ [] ∧ supportFamily M w = R}
  have : Fintype S := Fintype.ofFinite S
  let rep (R : S) : List (Fin b) := R.property.choose
  have hrep (R : S) : rep R ≠ [] ∧ supportFamily M (rep R) = R.val :=
    R.property.choose_spec
  let a : Fin b := ⟨0, hb⟩
  let Q : List (List (Fin b)) := Finset.univ.toList.map rep
  let w := a :: Q.flatten
  have hw : w ≠ [] := List.cons_ne_nil _ _
  have hcontains (u : List (Fin b)) (hu : u ≠ []) :
      ∃ x y, supportFamily M w = supportFamily M (x ++ u ++ y) := by
    let R : S := ⟨supportFamily M u, ⟨u, hu, rfl⟩⟩
    have hmem : rep R ∈ Q := List.mem_map.mpr ⟨R, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    obtain ⟨l, r, hlr⟩ := List.append_of_mem hmem
    refine ⟨a :: l.flatten, r.flatten, ?_⟩
    have hw' : w = (a :: l.flatten) ++ rep R ++ r.flatten := by
      change a :: Q.flatten = _
      rw [hlr, List.flatten_append, List.flatten_cons, List.append_assoc]
      rfl
    rw [hw']
    exact supportFamily_append_congr M
      (supportFamily_append_congr M rfl (hrep R).2) rfl
  obtain ⟨n, hn, hidem⟩ := exists_idempotentWordPower M w
  let v := repeatedEnergyWord w n
  have hv : v ≠ [] := List.length_pos_iff.mp (by
    rw [repeatedEnergyWord_length]
    exact Nat.mul_pos hn (List.length_pos_iff.mpr hw))
  refine ⟨v, hv, fun J _ => ⟨congrFun hidem J, ?_⟩⟩
  intro u hu
  obtain ⟨x, y, hxy⟩ := hcontains u hu
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hpower : supportFamily M v =
      supportFamily M ((repeatedEnergyWord w k ++ x) ++ u ++ y) := by
    change supportFamily M (repeatedEnergyWord w k ++ w) = _
    rw [List.append_assoc (repeatedEnergyWord w k ++ x) u y,
      List.append_assoc (repeatedEnergyWord w k) x (u ++ y),
      ← List.append_assoc x u y]
    exact supportFamily_append_congr M rfl hxy
  exact ⟨repeatedEnergyWord w k ++ x, y, congrFun hpower J⟩

end Agafonov.Algthermo.Energy
