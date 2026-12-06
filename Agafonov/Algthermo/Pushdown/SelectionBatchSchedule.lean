module
public import Agafonov.Algthermo.Pushdown.SelectionMacroBatch
public import Agafonov.Algthermo.Pushdown.SelectionStageOutput
public import Agafonov.Algthermo.MirrorSelectionTransport
public import Agafonov.Algthermo.CutMirrorSchedule
@[expose] public section

/-! # Repeated batches of reflected macro words

Theorem 8.3.
-/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage Agafonov.Algthermo.Storage.ContextFreeSelection
open scoped BigOperators Classical
noncomputable section

def macroBatchWord (j : ℕ) : Word := (macroBatch j).flatMap stageWord

/-- Concatenate the given number of copies of a finite word. -/
def repeatBatch (w : Word) : ℕ → Word
  | 0 => []
  | k+1 => repeatBatch w k ++ w

def macroBatchLevel (j : ℕ) : Word := repeatBatch (macroBatchWord j) (j*j)

def macroBatchTape : Tape := concatenate macroBatchLevel

def macroBatchHorizon (J : ℕ) : ℕ := (stageJoin macroBatchLevel J).length

theorem macroBatchWord_length (j : ℕ) :
    (macroBatchWord j).length = 6*j*8^j := by
  have h (l : List (List Macro)) (hl : ∀ w ∈ l, w.length = j) :
      (l.flatMap stageWord).length = l.length * (6*j) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)),
        List.length_cons, Nat.add_mul]
      have ha : (stageWord a).length = 6*j := by
        simp only [stageWord,List.length_append,List.length_reverse,macroWord_length,hl a (List.mem_cons_self)]
        omega
      rw [ha]
      omega
  rw [macroBatchWord,h _ (fun w hw => macroBatch_wordLength j w hw),macroBatch_length]
  exact Nat.mul_comm _ _

theorem macroBatchWord_pos (j : ℕ) (hj : 0 < j) : 0 < (macroBatchWord j).length := by
  rw [macroBatchWord_length]
  positivity

theorem repeatBatch_length (w : Word) (k : ℕ) : (repeatBatch w k).length = k*w.length := by
  induction k with
  | zero => simp [repeatBatch]
  | succ k ih =>
    rw [repeatBatch,List.length_append,ih,Nat.succ_mul]

theorem repeatBatch_add (w : Word) (a b : ℕ) :
    repeatBatch w (a+b) = repeatBatch w a ++ repeatBatch w b := by
  induction b with
  | zero => simp [repeatBatch]
  | succ b ih =>
    rw [Nat.add_succ,repeatBatch,repeatBatch,ih,List.append_assoc]

theorem macroBatchLevel_length (j : ℕ) :
    (macroBatchLevel j).length = (j*j)*(macroBatchWord j).length :=
  repeatBatch_length _ _

theorem macroBatchLevel_pos (J : ℕ) :
    0 < (macroBatchLevel (J+1)).length := by
  rw [macroBatchLevel_length]
  exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos J) (Nat.succ_pos J))
    (macroBatchWord_pos _ (Nat.succ_pos J))

theorem macroBatchHorizon_succ (J : ℕ) :
    macroBatchHorizon (J+1) = macroBatchHorizon J + (macroBatchLevel (J+1)).length := by
  simp only [macroBatchHorizon,stageJoin_succ,List.length_append]

theorem macroBatchHorizon_mono : Monotone macroBatchHorizon := by
  apply monotone_nat_of_le_succ
  intro j
  rw [macroBatchHorizon_succ]
  omega

theorem macroBatchHorizon_ge (J : ℕ) : J ≤ macroBatchHorizon J :=
  stageJoin_length_ge macroBatchLevel macroBatchLevel_pos J

theorem macroBatch_at_horizon (J : ℕ) :
    prefixList macroBatchTape (macroBatchHorizon J) = stageJoin macroBatchLevel J :=
  concatenate_stageJoin macroBatchLevel macroBatchLevel_pos J

theorem macroBatch_horizon_bracket (n : ℕ) :
    ∃ J, macroBatchHorizon J ≤ n ∧ n < macroBatchHorizon (J+1) := by
  have hex : ∃ K, n < macroBatchHorizon K := ⟨n+1,
    (Nat.lt_succ_self n).trans_le (macroBatchHorizon_ge (n+1))⟩
  let K := Nat.find hex
  have hk : n < macroBatchHorizon K := Nat.find_spec hex
  cases hK : K with
  | zero =>
    have h0 : macroBatchHorizon 0 = 0 := rfl
    rw [hK,h0] at hk
    omega
  | succ J =>
    have hJ : J < K := by omega
    have hle : macroBatchHorizon J ≤ n := by
      apply le_of_not_gt
      intro hbad
      exact (Nat.not_le_of_lt hJ) (Nat.find_min' hex hbad)
    exact ⟨J,hle,by simpa only [hK] using hk⟩

theorem macroBatchWord_growth (J : ℕ) (hJ : 1 ≤ J) :
    (macroBatchWord (J+1)).length ≤ 16*(macroBatchWord J).length := by
  rw [macroBatchWord_length,macroBatchWord_length,pow_succ]
  calc
    6*(J+1)*(8^J*8) ≤ 6*(2*J)*(8^J*8) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (by omega))
    _ = 16*(6*J*8^J) := by ring

theorem macroBatchHorizon_last (J : ℕ) (hJ : 0 < J) :
    J*J*(macroBatchWord J).length ≤ macroBatchHorizon J := by
  cases J with
  | zero => omega
  | succ i =>
    rw [macroBatchHorizon_succ,macroBatchLevel_length]
    omega

/-- A physical prefix consists of completed levels, complete batches in
the next level, and a proper prefix of the following batch. -/
theorem macroBatch_prefix_geometry (n : ℕ) :
    ∃ (J k : ℕ) (r : Word), k ≤ (J+1)*(J+1) ∧ r.length < (macroBatchWord (J+1)).length ∧
      macroBatchHorizon J ≤ n ∧ n < macroBatchHorizon (J+1) ∧
      prefixList macroBatchTape n = (stageJoin macroBatchLevel J ++
        repeatBatch (macroBatchWord (J+1)) k) ++ r ∧
      r <+: macroBatchWord (J+1) := by
  obtain ⟨J,hJ,hJ'⟩ := macroBatch_horizon_bracket n
  let w := macroBatchWord (J+1)
  let p := w.length
  let k := (n-macroBatchHorizon J)/p
  let a := (n-macroBatchHorizon J)%p
  have hp : 0 < p := macroBatchWord_pos _ (Nat.succ_pos J)
  have ha : a < p := Nat.mod_lt _ hp
  have hk : k < (J+1)*(J+1) := by
    apply (Nat.div_lt_iff_lt_mul hp).2
    rw [macroBatchHorizon_succ,macroBatchLevel_length] at hJ'
    change n < macroBatchHorizon J + (J+1)*(J+1)*p at hJ'
    omega
  let r := w.take a
  have hrlen : r.length = a := List.length_take_of_le ha.le
  have hlen : ((stageJoin macroBatchLevel J ++ repeatBatch w k) ++ r).length = n := by
    rw [List.length_append,List.length_append,repeatBatch_length,hrlen]
    have hdiv := Nat.div_add_mod (n-macroBatchHorizon J) p
    change p*k+a = n-macroBatchHorizon J at hdiv
    change macroBatchHorizon J + k*p+a = n
    rw [Nat.mul_comm k p]
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
  have hfull : stageJoin macroBatchLevel (J+1) =
      ((stageJoin macroBatchLevel J ++ repeatBatch w k) ++ r) ++
        (w.drop a ++ repeatBatch w d) := by
    rw [stageJoin_succ]
    change stageJoin macroBatchLevel J ++ repeatBatch w ((J+1)*(J+1)) = _
    rw [hd,repeatBatch_add,repeatBatch]
    have htake : w.take a ++ (w.drop a ++ repeatBatch w d) =
        w ++ repeatBatch w d := by rw [← List.append_assoc, List.take_append_drop]
    simp only [List.append_assoc,r,htake]
  have hprefix : prefixList macroBatchTape n = (stageJoin macroBatchLevel J ++ repeatBatch w k) ++ r := by
    have hlong := macroBatch_at_horizon (J+1)
    have ht : (prefixList macroBatchTape (macroBatchHorizon (J+1))).take n =
        prefixList macroBatchTape n := by
      have H := prefix_add macroBatchTape n (macroBatchHorizon (J+1)-n)
      rw [Nat.add_sub_of_le hJ'.le] at H
      rw [H,List.take_append_of_le_length (by rw [prefix_length])]
      exact List.take_of_length_le (by rw [prefix_length])
    rw [← ht,hlong,hfull,List.take_append_of_le_length hlen.ge,← hlen,List.take_length]
  refine ⟨J,k,r,hk.le,?_,hJ,hJ',hprefix,?_⟩
  · simpa only [hrlen] using ha
  · exact ⟨w.drop a,List.take_append_drop a w⟩

/-- The horizon index in the geometry tends to infinity on long prefixes. -/
theorem macroBatch_geometry_index (n J K : ℕ) (hn : macroBatchHorizon K ≤ n)
    (hJ : n < macroBatchHorizon (J+1)) : K ≤ J := by
  by_cases h : K ≤ J
  · exact h
  · have H := macroBatchHorizon_mono (show J+1 ≤ K by omega)
    omega

end
end Agafonov.Algthermo.Pushdown
