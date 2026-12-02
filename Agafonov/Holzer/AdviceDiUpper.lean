import Agafonov.Holzer.AdviceScheduledProgram
import Agafonov.Holzer.GapReduction
import Agafonov.Holzer.ComplexityTheorems
import Mathlib.Tactic.Ring

/-!
# Advice upper inclusion

Holzer (2002), Theorem 26 (Petersen). The existing literal projection
construction specializes the scheduled program on the complete word
to the original input, fixing the advice coordinates to constants.
-/

namespace Agafonov.Holzer

noncomputable section

/-- Specialize the prefix to constants and retain the suffix
variables (Holzer, Theorem 26). -/
def advicePrefixLiteral (a : List Bool) (n : ℕ)
    (i : Fin (a.length+n)) : HolzerGapLiteral n :=
  if h : i.val < a.length then .const (a[i.val]'h)
  else .literal ⟨i.val-a.length,by have hi := i.isLt; omega⟩ true

private theorem advice_prefix_eval (a w : List Bool)
    (i : Fin (a.length+w.length)) :
    (advicePrefixLiteral a w.length i).eval (HolzerBPInput w) =
      HolzerBPInput (a++w) (Fin.cast (List.length_append (as := a) (bs := w)).symm i) := by
  have hi := i.isLt
  have hz : i.val < (a++w).length := by
    rw [List.length_append]
    exact hi
  by_cases h : i.val < a.length
  · rw [advicePrefixLiteral,dif_pos h]
    change a[i.val]'h = (a++w)[i.val]'hz
    rw [List.getElem_append,dif_pos h]
  · have hj : i.val-a.length < w.length := by omega
    rw [advicePrefixLiteral,dif_neg h]
    change w[i.val-a.length]'hj = (a++w)[i.val]'hz
    rw [List.getElem_append,dif_neg h]

/-- Transport the input assignment at a variable length, avoiding
dependent rewriting of an individual program's length index
(Holzer, Theorem 26). -/
private theorem advice_program_transport
    (G : (n : ℕ) → HolzerLayeredProgram n)
    (z : List Bool) (N : ℕ) (h : z.length=N) (x : Fin N → Bool)
    (hx : ∀ i : Fin N, x i=HolzerBPInput z (Fin.cast h.symm i)) :
    HolzerBPAccepts (G N) x ↔
      HolzerBPAccepts (G z.length) (HolzerBPInput z) := by
  subst N
  have he : x=HolzerBPInput z := by
    funext i
    exact hx i
  rw [he]

/-- The program on the original variables, with every advice
query replaced by a constant relay (Holzer, Theorem 26). -/
def adviceSpecializedProgram {k q : ℕ} (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (a : List Bool)
    (n : ℕ) : HolzerLayeredProgram n :=
  holzerBPProjection (advicePrefixLiteral a n)
    (adviceScheduledProgram M hP (a.length+n))

/-- Projection preserves the scheduled width (Holzer, Theorem 26). -/
theorem adviceSpecializedProgram_width {k q : ℕ} (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (a : List Bool) (n : ℕ) :
    (adviceSpecializedProgram M hP a n).width = (q+2)*2^k :=
  adviceScheduledProgram_width M hP (a.length+n)

/-- Projection preserves determinism at every slot (Holzer,
Theorem 26). -/
theorem adviceSpecializedProgram_det {k q : ℕ} (M : HolzerMachine Bool k q)
    (hP : HolzerP (HolzerUniformExecution M)) (a : List Bool) (n : ℕ) :
    HolzerBPDeterministic (adviceSpecializedProgram M hP a n) :=
  holzerBP_projection_det _ _ (adviceScheduledProgram_det M hP _)

/-- Specialization preserves acceptance on the concatenated word,
including when the suffix is empty (Holzer, Theorem 26). -/
theorem adviceSpecializedProgram_accepts {k q : ℕ} (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (hP : HolzerP (HolzerUniformExecution M)) (a w : List Bool) :
    HolzerBPAccepts (adviceSpecializedProgram M hP a w.length)
      (HolzerBPInput w) ↔ HolzerUniformAccepts M (a++w) := by
  unfold adviceSpecializedProgram
  rw [holzerBP_projection_accepts]
  exact (advice_program_transport (adviceScheduledProgram M hP)
    (a++w) (a.length+w.length) List.length_append _
    (advice_prefix_eval a w)).trans
      (adviceScheduledProgram_accepts M hd hP (a++w))

private theorem advice_total_length_bound (a n D d : ℕ)
    (ha : a ≤ D*(n+1)^d) :
    a+n+2 ≤ (D+2)*(n+1)^(d+1) := by
  have hbase : 1 ≤ n+1 := by omega
  have hp : (n+1)^d ≤ (n+1)^(d+1) :=
    Nat.pow_le_pow_right hbase (Nat.le_succ d)
  have hn : n+1 ≤ (n+1)^(d+1) := by
    calc
      n+1 = (n+1)^1 := (pow_one _).symm
      _ ≤ (n+1)^(d+1) := Nat.pow_le_pow_right hbase (by omega)
  have hm := Nat.mul_le_mul_left D hp
  calc
    a+n+2 ≤ D*(n+1)^(d+1)+2*(n+1)^(d+1) := by omega
    _ = _ := by ring

/-- Polynomial advice gives a polynomial depth bound in the
original input length (Holzer, Theorem 26). -/
theorem adviceSpecializedProgram_depth_bound {k q : ℕ}
    (M : HolzerMachine Bool k q) (hP : HolzerP (HolzerUniformExecution M))
    (a : List Bool) (n D d : ℕ) (ha : a.length ≤ D*(n+1)^d) :
    (adviceSpecializedProgram M hP a n).depth ≤
      (q*(D+2)^k*(k+1))*(n+1)^((d+1)*k) := by
  change (adviceScheduledProgram M hP (a.length+n)).depth ≤ _
  rw [adviceScheduledProgram_depth,adviceBudget]
  have hp := Nat.pow_le_pow_left (advice_total_length_bound a.length n D d ha) k
  calc
    _ ≤ q*((D+2)*(n+1)^(d+1))^k*(k+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q hp)
    _ = _ := by
      rw [mul_pow,← pow_mul]
      ring

/-- Holzer, Theorem 26, upper inclusion: polynomial advice to
any deterministic uniform data-independent machine gives
constant-width branching programs. Only defined-time agreement
is needed, so all three trajectory modes are covered. -/
theorem HolzerAdviceDiUpperStatement_holds : HolzerAdviceDiUpperStatement := by
  intro k _hk mode A hA
  obtain ⟨S,hS,α,D,d,_hD,hα,hA⟩ := hA
  obtain ⟨_,_,_,q,M,hd,_,hi,hM⟩ := hS
  let hP := advice_mode_P M mode hi
  refine ⟨fun n => adviceSpecializedProgram M hP (α n) n,
    (q+2)*2^k,q*(D+2)^k*(k+1),(d+1)*k,?_,?_,?_,?_⟩
  · exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  · have hq : 0 < q := Nat.zero_lt_of_lt M.start.isLt
    exact Nat.mul_pos (Nat.mul_pos hq (Nat.pow_pos (by omega)))
      (Nat.succ_pos k)
  · intro n
    refine ⟨?_,adviceSpecializedProgram_depth_bound M hP (α n) n D d (hα n),
      fun _ => adviceSpecializedProgram_det M hP (α n) n⟩
    exact (adviceSpecializedProgram_width M hP (α n) n).le
  · intro w
    rw [hA w,← hM]
    change HolzerUniformAccepts M (α w.length++w) ↔ _
    exact (adviceSpecializedProgram_accepts M (hd rfl) hP
      (α w.length) w).symm

/-- Holzer, Theorem 26, upper inclusion of the whole advice union
in nonuniform NC¹, by the backward Barrington theorem. -/
theorem HolzerAdviceDiUnionStatement_holds : HolzerAdviceDiUnionStatement := by
  intro mode A hA
  obtain ⟨k,hk,hA⟩ := hA
  exact HolzerBarringtonBackwardStatement_holds
    (holzerConstantWidth_det_subset
      (HolzerAdviceDiUpperStatement_holds k hk mode hA))

end

end Agafonov.Holzer

#print axioms Agafonov.Holzer.adviceSpecializedProgram_width
#print axioms Agafonov.Holzer.adviceSpecializedProgram_det
#print axioms Agafonov.Holzer.adviceSpecializedProgram_accepts
#print axioms Agafonov.Holzer.adviceSpecializedProgram_depth_bound
#print axioms Agafonov.Holzer.HolzerAdviceDiUpperStatement_holds
#print axioms Agafonov.Holzer.HolzerAdviceDiUnionStatement_holds
