module
public import Agafonov.Algthermo.Pushdown.SelectionBatchSchedule
public import Agafonov.Algthermo.CutMirrorNormality
@[expose] public section

/-! Passage from complete reflected-macro batches to normality at every
input prefix. Repeating each level quadratically makes the unfinished
batch negligible, while each full batch has discrepancy of order 8^j.
Theorem 8.3. -/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage
noncomputable section

/-- A tape agrees with a given word on a particular finite interval. -/
def readsWord (x : Tape) (a : ℕ) (u : Word) : Prop :=
  ∀ i < u.length, x (a+i) = (u[i]?).getD 0

theorem readsWord_append {x : Tape} {a : ℕ} {u v : Word}
    (h : readsWord x a (u++v)) :
    readsWord x a u ∧ readsWord x (a+u.length) v := by
  constructor
  · intro i hi
    have H := h i (by simp; omega)
    rwa [List.getElem?_append_left hi] at H
  · intro i hi
    have H := h (u.length+i) (by simp; omega)
    rwa [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      ← Nat.add_assoc] at H

theorem readsWord_prefix (x : Tape) (n : ℕ) :
    readsWord x 0 (prefixList x n) := by
  intro i hi
  have hn : i<n := by simpa using hi
  rw [Nat.zero_add, List.getElem?_eq_getElem hi]
  simp [prefixList]

/-- Uniform discrepancy on one batch propagates to a concatenation of
copies of that batch. The tape after the interval is arbitrary. -/
theorem repeatBatch_discrepancy (x : Tape) (v w : Word) (C : ℕ)
    (hb : ∀ a, readsWord x a v →
      2^w.length*cutSegmentCount x w a v.length ≤ v.length+C ∧
        v.length ≤ 2^w.length*cutSegmentCount x w a v.length+C)
    (k a : ℕ) (h : readsWord x a (repeatBatch v k)) :
    2^w.length*cutSegmentCount x w a (repeatBatch v k).length ≤
        (repeatBatch v k).length+k*C ∧
      (repeatBatch v k).length ≤
        2^w.length*cutSegmentCount x w a (repeatBatch v k).length+k*C := by
  induction k with
  | zero => simp [repeatBatch, cutSegmentCount]
  | succ k ih =>
    rw [repeatBatch] at h ⊢
    obtain ⟨hL,hR⟩ := readsWord_append h
    obtain ⟨h1,h2⟩ := ih hL
    obtain ⟨h3,h4⟩ := hb (a+(repeatBatch v k).length) hR
    rw [List.length_append, cutSegmentCount_add, Nat.mul_add, Nat.succ_mul]
    omega

/-- The tape of repeated complete batches is normal if a full batch
has the stipulated two-sided count discrepancy, including starts at
the end of the batch that can cross its boundary. -/
theorem macroBatch_normal_of_discrepancy
    (hbatch : ∀ w : Word, 0<w.length → ∃ C : ℕ, ∀ (x : Tape) (a j : ℕ), 0<j →
      readsWord x a (macroBatchWord j) →
      2^w.length*cutSegmentCount x w a (macroBatchWord j).length ≤
        (macroBatchWord j).length+C*8^j ∧
      (macroBatchWord j).length ≤
        2^w.length*cutSegmentCount x w a (macroBatchWord j).length+C*8^j) :
    IsNormal macroBatchTape := by
  intro w e he
  by_cases hw : 0<w.length
  · obtain ⟨C,hC⟩ := hbatch w hw
    let B := 2^w.length
    let D := 4*e
    let K := max (D*C) (max (16*(D*B)) 1)
    let A := D*B*macroBatchHorizon K
    have hK1 : 1≤K := (le_max_right _ _).trans (le_max_right _ _)
    have hKC : D*C≤K := le_max_left _ _
    have hKB : 16*(D*B)≤K := (le_max_left _ _).trans (le_max_right _ _)
    have hD : 0<D := by dsimp [D]; omega
    have hsmall (j : ℕ) (hj : K≤j) :
        D*(C*8^j)≤(macroBatchWord j).length := by
      rw [macroBatchWord_length, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ((hKC.trans hj).trans (by omega))
    have hrepeat (j k a : ℕ) (hj : K≤j)
        (hr : readsWord macroBatchTape a (repeatBatch (macroBatchWord j) k)) :
        D*B*cutSegmentCount macroBatchTape w a (repeatBatch (macroBatchWord j) k).length ≤
          D*(repeatBatch (macroBatchWord j) k).length+(repeatBatch (macroBatchWord j) k).length ∧
        D*(repeatBatch (macroBatchWord j) k).length ≤
          D*B*cutSegmentCount macroBatchTape w a (repeatBatch (macroBatchWord j) k).length+
          (repeatBatch (macroBatchWord j) k).length := by
      obtain ⟨h1,h2⟩ := repeatBatch_discrepancy macroBatchTape (macroBatchWord j) w (C*8^j)
        (fun a ha => hC _ a j (hK1.trans hj) ha) k a hr
      have hcharge : D*(k*(C*8^j)) ≤ (repeatBatch (macroBatchWord j) k).length := by
        rw [repeatBatch_length, show D*(k*(C*8^j))=k*(D*(C*8^j)) by ring]
        exact Nat.mul_le_mul_left k (hsmall j hj)
      have h1' := Nat.mul_le_mul_left D h1
      have h2' := Nat.mul_le_mul_left D h2
      dsimp only [B] at *
      rw [Nat.mul_add, ← Nat.mul_assoc] at h1'
      rw [Nat.mul_add, ← Nat.mul_assoc] at h2'
      omega
    have hhor (J : ℕ) (hj : K≤J) :
        D*B*blockCount macroBatchTape w (macroBatchHorizon J) ≤
          D*macroBatchHorizon J+macroBatchHorizon J+A ∧
        D*macroBatchHorizon J ≤
          D*B*blockCount macroBatchTape w (macroBatchHorizon J)+macroBatchHorizon J+A := by
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
      clear hj
      induction l with
      | zero =>
        simp only [Nat.add_zero]
        have hcount := cutBlockCount_le_length macroBatchTape w (macroBatchHorizon K)
        have h1 := Nat.mul_le_mul_left (D*B) hcount
        have hBpos : 0<B := by dsimp [B]; positivity
        have hB : 1≤B := by omega
        have h2 := Nat.mul_le_mul_left D
          (show macroBatchHorizon K ≤ B*macroBatchHorizon K from
            by simpa only [one_mul] using Nat.mul_le_mul_right (macroBatchHorizon K) hB)
        dsimp only [A]
        rw [← Nat.mul_assoc] at h2
        omega
      | succ l ih =>
        let J := K+l
        have hJ : K≤J := Nat.le_add_right _ _
        have hread : readsWord macroBatchTape 0
            (stageJoin macroBatchLevel J ++ macroBatchLevel (J+1)) := by
          rw [← stageJoin_succ, ← macroBatch_at_horizon]
          exact readsWord_prefix _ _
        obtain ⟨_,hR⟩ := readsWord_append hread
        have hR' : readsWord macroBatchTape (macroBatchHorizon J)
            (repeatBatch (macroBatchWord (J+1)) ((J+1)*(J+1))) := by
          simpa only [Nat.zero_add, macroBatchHorizon, macroBatchLevel] using hR
        have ⟨h1,h2⟩ := hrepeat (J+1) _ _ (by omega) hR'
        change D*B*cutSegmentCount macroBatchTape w (macroBatchHorizon J)
          (macroBatchLevel (J+1)).length ≤
          D*(macroBatchLevel (J+1)).length+(macroBatchLevel (J+1)).length at h1
        change D*(macroBatchLevel (J+1)).length ≤
          D*B*cutSegmentCount macroBatchTape w (macroBatchHorizon J)
            (macroBatchLevel (J+1)).length+(macroBatchLevel (J+1)).length at h2
        obtain ⟨ih1,ih2⟩ := ih
        change D*B*blockCount macroBatchTape w (macroBatchHorizon J) ≤
          D*macroBatchHorizon J+macroBatchHorizon J+A at ih1
        change D*macroBatchHorizon J ≤
          D*B*blockCount macroBatchTape w (macroBatchHorizon J)+macroBatchHorizon J+A at ih2
        rw [show K+(l+1)=J+1 by rfl,macroBatchHorizon_succ,cutBlockCount_add]
        simp only [Nat.mul_add]
        omega
    refine ⟨max (macroBatchHorizon K) A, fun n hn => ?_⟩
    obtain ⟨J,k,r,hk,hr,hJ,hJ',hprefix,_⟩ := macroBatch_prefix_geometry n
    have hJK : K≤J := macroBatch_geometry_index n J K ((le_max_left _ _).trans hn) hJ'
    have hAn : A≤n := (le_max_right _ _).trans hn
    let v := repeatBatch (macroBatchWord (J+1)) k
    have hnlen : n=macroBatchHorizon J+v.length+r.length := by
      have H := congrArg List.length hprefix
      simpa only [prefix_length,List.length_append,macroBatchHorizon,v] using H
    have hread : readsWord macroBatchTape 0 ((stageJoin macroBatchLevel J++v)++r) := by
      rw [← hprefix]
      exact readsWord_prefix _ _
    obtain ⟨hleft,_⟩ := readsWord_append hread
    obtain ⟨_,hRv⟩ := readsWord_append hleft
    have hRv' : readsWord macroBatchTape (macroBatchHorizon J) v := by
      simpa only [macroBatchHorizon,Nat.zero_add] using hRv
    obtain ⟨h1,h2⟩ := hhor J hJK
    obtain ⟨h3,h4⟩ := hrepeat (J+1) k (macroBatchHorizon J) (by omega) hRv'
    change D*B*cutSegmentCount macroBatchTape w (macroBatchHorizon J) v.length ≤
      D*v.length+v.length at h3
    change D*v.length ≤ D*B*cutSegmentCount macroBatchTape w (macroBatchHorizon J)
      v.length+v.length at h4
    have hrcharge : D*B*r.length≤n := by
      have hJ1 : 1≤J := hK1.trans hJK
      have hJ2 : 16*(D*B)≤J*J := (hKB.trans hJK).trans
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left J hJ1)
      calc
        _ ≤ D*B*(macroBatchWord (J+1)).length := Nat.mul_le_mul_left _ hr.le
        _ ≤ D*B*(16*(macroBatchWord J).length) :=
          Nat.mul_le_mul_left _ (macroBatchWord_growth J hJ1)
        _ = (16*(D*B))*(macroBatchWord J).length := by ring
        _ ≤ J*J*(macroBatchWord J).length := Nat.mul_le_mul_right _ hJ2
        _ ≤ _ := (macroBatchHorizon_last J hJ1).trans hJ
    have hR := cutSegmentCount_le_length macroBatchTape w (macroBatchHorizon J+v.length) r.length
    have hR' := (Nat.mul_le_mul_left (D*B) hR).trans hrcharge
    have hBr : 1≤B := by
      have hb : 0<B := by dsimp [B]; positivity
      omega
    have hR'' : D*r.length≤n := by
      calc
        _ ≤ D*B*r.length := by
          have h := Nat.mul_le_mul_right r.length (Nat.mul_le_mul_left D hBr)
          simpa only [Nat.mul_one] using h
        _ ≤ _ := hrcharge
    have hcnt : blockCount macroBatchTape w n =
        blockCount macroBatchTape w (macroBatchHorizon J)+
          cutSegmentCount macroBatchTape w (macroBatchHorizon J) v.length+
          cutSegmentCount macroBatchTape w (macroBatchHorizon J+v.length) r.length := by
      rw [hnlen,cutBlockCount_add,cutBlockCount_add]
    have hsplitD : D*n = D*macroBatchHorizon J+D*v.length+D*r.length := by
      rw [hnlen]
      ring
    have hsplitC : D*B*blockCount macroBatchTape w n =
        D*B*blockCount macroBatchTape w (macroBatchHorizon J)+
        D*B*cutSegmentCount macroBatchTape w (macroBatchHorizon J) v.length+
        D*B*cutSegmentCount macroBatchTape w (macroBatchHorizon J+v.length) r.length := by
      rw [hcnt]
      ring
    have hUpper : D*B*blockCount macroBatchTape w n ≤ D*n+4*n := by
      rw [hsplitC,hsplitD]
      omega
    have hLower : D*n ≤ D*B*blockCount macroBatchTape w n+4*n := by
      rw [hsplitC,hsplitD]
      omega
    change e*(B*blockCount macroBatchTape w n) ≤ e*n+n ∧
      e*n ≤ e*(B*blockCount macroBatchTape w n)+n
    dsimp only [D] at hUpper hLower
    rw [show 4*e*B*blockCount macroBatchTape w n=
        4*(e*(B*blockCount macroBatchTape w n)) by ring,
      show 4*e*n=4*(e*n) by ring] at hUpper hLower
    omega
  · have hnil : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    refine ⟨0,fun n _ => ?_⟩
    simp [blockCount_nil]

end
end Agafonov.Algthermo.Pushdown
