module
public import Agafonov.Algthermo.Pushdown.RationalPaddingIndex
public import Agafonov.Algthermo.Pushdown.RationalPaddingPullGambler
public import Agafonov.Algthermo.StorageRun
@[expose] public section

/-! The finite padding routine and the periodic infinite tape agree at
each complete padding block (Corollary 4.4). -/

namespace Agafonov.Algthermo.Pushdown

open Agafonov Agafonov.Algthermo.Storage
noncomputable section

private theorem padFromPhase_finish {p : ℕ} (hp : 0 < p) (h : ℕ)
    (u v : Word) (i : Fin p) (hu : u.length + i.val = p) :
    padFromPhase hp h i (u ++ v) =
      u ++ List.replicate h 0 ++ padFromPhase hp h ⟨0,hp⟩ v := by
  induction u generalizing i with
  | nil => simp at hu; omega
  | cons a u ih =>
    simp only [List.length_cons] at hu
    by_cases hi : i.val + 1 < p
    · have hs : u.length + (sourcePaddingPhase hp i).val = p := by
        simp [sourcePaddingPhase, hi]; omega
      rw [List.cons_append, padFromPhase, fillerAfter, ite_eq_left hi, List.nil_append,
        ih _ hs]
      simp [List.cons_append, List.append_assoc]
    · have hn : u.length = 0 := by omega
      have hnil : u = [] := List.length_eq_zero_iff.mp hn
      subst u
      simp [padFromPhase, fillerAfter, sourcePaddingPhase, hi]

private theorem prefix_const_zero (n : ℕ) :
    prefixList (fun _ => (0 : Bit)) n = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show n+1=1+n by omega, prefix_add]
    change [0] ++ prefixList (fun _ => (0 : Bit)) n = _
    rw [ih]
    rw [Nat.add_comm 1 n, List.replicate_succ]
    rfl

private theorem padded_shift_block (p h k : ℕ) (hp : 0 < p) (x : Tape) :
    prefixList (fun i => periodicPad p (p+h) 0 x ((p+h)*k+i)) (p+h) =
      prefixList (fun i => x (p*k+i)) p ++ List.replicate h 0 := by
  rw [prefix_add]
  congr 1
  · unfold prefixList
    congr 1
    funext i
    change periodicPad p (p+h) (0 : Bit) x ((p+h)*k+i.val) = x (p*k+i.val)
    rw [periodicPad_at_block (p:=p) (q:=p+h) (j:=k) (i:=i.val)
      (by omega) (by have := i.isLt; omega) 0 x, ite_eq_left i.isLt]
  · rw [← prefix_const_zero h]
    unfold prefixList
    congr 1
    funext i
    change periodicPad p (p+h) (0 : Bit) x ((p+h)*k+(p+i.val)) = 0
    rw [periodicPad_at_block (p:=p) (q:=p+h) (j:=k) (i:=p+i.val)
      (by omega) (by have := i.isLt; omega) 0 x, ite_eq_right (by omega : ¬ p+i.val < p)]

/-- Every complete padded prefix is the actual expansion of the equally
many source blocks. -/
theorem padFromPhase_prefix_endpoint (p h : ℕ) (hp : 0 < p) (x : Tape) (k : ℕ) :
    padFromPhase hp h ⟨0,hp⟩ (prefixList x (p*k)) =
      prefixList (periodicPad p (p+h) 0 x) ((p+h)*k) := by
  induction k generalizing x with
  | zero => simp [padFromPhase]
  | succ k ih =>
    rw [show p*(k+1)=p+p*k by ring, prefix_add,
      padFromPhase_finish hp h _ _ _ (by simp), ih]
    rw [show (p+h)*(k+1)=(p+h)+(p+h)*k by ring, prefix_add]
    have hzero := padded_shift_block p h 0 hp x
    simp only [Nat.mul_zero, Nat.zero_add] at hzero
    rw [hzero]
    congr 1
    unfold prefixList
    congr 1
    funext i
    change periodicPad p (p+h) (0 : Bit) (fun j => x (p+j)) i.val =
      periodicPad p (p+h) 0 x (p+h+i.val)
    have hq : 0 < p+h := by omega
    unfold periodicPad retainedRank
    have hm : (p+h+i.val) % (p+h) = i.val % (p+h) := by
      simp
    have hd : (p+h+i.val) / (p+h) = i.val / (p+h)+1 := by
      calc
        _ = (i.val + (p+h)*1)/(p+h) := by simp [Nat.add_comm]
        _ = _ := Nat.add_mul_div_left _ _ hq
    rw [hm, hd, Nat.mul_add]
    by_cases hh : i.val % (p+h) < p
    · simp only [ite_eq_left hh,Nat.mul_one]
      congr 1
      omega
    · rw [ite_eq_right hh,ite_eq_right hh]

end
end Agafonov.Algthermo.Pushdown
