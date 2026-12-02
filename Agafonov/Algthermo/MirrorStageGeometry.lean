-- Agafonov/Algthermo/MirrorStageGeometry.lean
import Agafonov.Algthermo.PushdownEntropy
import Agafonov.NormalityDimension

/-!
# Geometry of the lexicographic and mirrored stages

Finite initial concatenations agree with the actual tape at every
covered position. The stage lengths and divisibility assertions are
independent of the occurrence-count estimates.
-/

namespace Agafonov.Algthermo.Storage

private theorem flatMap_constant_length {A B : Type} (f : A → List B)
    (k : ℕ) (hf : ∀ a, (f a).length = k) (l : List A) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
      change (f a ++ l.flatMap f).length = (l.length+1)*k
      rw [List.length_append, hf a, ih, Nat.succ_mul, Nat.add_comm]

/-- Each binary integer contributes exactly one word of length j. -/
theorem lexStage_length (j : ℕ) : (lexStage j).length = j*2^j := by
  unfold lexStage
  calc
    _ = (List.range (2^j)).length*j :=
      flatMap_constant_length
        (fun m : ℕ => List.ofFn fun i : Fin j =>
          (if m.testBit (j-1-i.val) then 1 else 0 : Bit))
        j (fun _ => List.length_ofFn) _
    _ = j*2^j := by rw [List.length_range, Nat.mul_comm]

/-- The two halves have equal length. -/
theorem mirrorStage_length (j : ℕ) :
    (mirror (lexStage j)).length = 2*(j*2^j) := by
  unfold mirror
  rw [List.length_append, List.length_reverse, lexStage_length, two_mul]

/-- The finite concatenation of the first j positive-index stages. -/
def stageAssembly (stage : ℕ → Word) (j : ℕ) : Word :=
  (List.range j).flatMap fun i => stage (i+1)

/-- Appending one stage does not alter the earlier stages. -/
theorem stageAssembly_succ (stage : ℕ → Word) (j : ℕ) :
    stageAssembly stage (j+1) = stageAssembly stage j ++ stage (j+1) := by
  unfold stageAssembly
  rw [List.range_succ]
  simp

/-- The earlier finite concatenation is an initial segment of the
later concatenation. -/
theorem stageAssembly_extend (stage : ℕ → Word) {j k : ℕ} (h : j ≤ k) :
    ∃ v : Word, stageAssembly stage k = stageAssembly stage j ++ v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact ⟨[],by simp⟩
  | succ d ih =>
      obtain ⟨v,hv⟩ := ih (by omega)
      refine ⟨v++stage (j+d+1), (stageAssembly_succ stage (j+d)).trans ?_⟩
      rw [hv, List.append_assoc]

/-- Positive-index nonempty stages give enough symbols to evaluate
the frozen tape definition without its default symbol. -/
theorem stageAssembly_length_ge (stage : ℕ → Word)
    (hstage : ∀ j : ℕ, 0 < (stage (j+1)).length) (j : ℕ) :
    j ≤ (stageAssembly stage j).length := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
      rw [stageAssembly_succ, List.length_append]
      have H := hstage j
      omega

/-- Every index inside an assembled word gives the same symbol as
the actual infinite concatenation, irrespective of how many stages
the tape definition used to evaluate that index. -/
theorem concatenate_agrees_assembly (stage : ℕ → Word)
    (hstage : ∀ j : ℕ, 0 < (stage (j+1)).length)
    (j n : ℕ) (hn : n < (stageAssembly stage j).length) :
    concatenate stage n = ((stageAssembly stage j)[n]?).getD 0 := by
  change ((stageAssembly stage (n+1))[n]?).getD 0 = _
  have hn' : n < (stageAssembly stage (n+1)).length :=
    (Nat.lt_succ_self n).trans_le (stageAssembly_length_ge stage hstage (n+1))
  rcases le_total j (n+1) with h | h
  · obtain ⟨v,hv⟩ := stageAssembly_extend stage h
    rw [hv, List.getElem?_append_left hn]
  · obtain ⟨v,hv⟩ := stageAssembly_extend stage h
    rw [hv, List.getElem?_append_left hn']

/-- Exact indexing of a symbol within a positive-index stage. -/
theorem concatenate_stage_symbol (stage : ℕ → Word)
    (hstage : ∀ j : ℕ, 0 < (stage (j+1)).length)
    (j i : ℕ) (hi : i < (stage (j+1)).length) :
    concatenate stage ((stageAssembly stage j).length+i) =
      ((stage (j+1))[i]?).getD 0 := by
  have h : (stageAssembly stage j).length+i <
      (stageAssembly stage (j+1)).length := by
    rw [stageAssembly_succ, List.length_append]
    omega
  rw [concatenate_agrees_assembly stage hstage (j+1) _ h,
    stageAssembly_succ, List.getElem?_append_right (by omega)]
  rw [Nat.add_sub_cancel_left]

/-- The stage endpoints for lexicographic words tend to infinity. -/
theorem lexStageAssembly_length_ge (j : ℕ) :
    j ≤ (stageAssembly lexStage j).length := by
  apply stageAssembly_length_ge
  intro i
  rw [lexStage_length]
  positivity

/-- The mirrored stage endpoints also tend to infinity. -/
theorem mirrorStageAssembly_length_ge (j : ℕ) :
    j ≤ (stageAssembly (fun i => mirror (lexStage i)) j).length := by
  apply stageAssembly_length_ge
  intro i
  rw [mirrorStage_length]
  positivity

/-- The last complete lexicographic stage alone supplies the
exponential lower bound on cumulative length. -/
theorem lexStageAssembly_last (j : ℕ) :
    (j+1)*2^(j+1) ≤ (stageAssembly lexStage (j+1)).length := by
  rw [stageAssembly_succ, List.length_append, lexStage_length]
  exact Nat.le_add_left _ _

/-- Each sufficiently late forward half is an integer number of
macros of power-of-two length. -/
theorem lexStage_macro_dvd (t j : ℕ) (h : t ≤ j) :
    2^t ∣ (lexStage j).length := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(t+d)*2^d,?_⟩
  rw [lexStage_length, pow_add]
  ac_rfl

/-- The reverse half has the same macro alignment. -/
theorem lexStage_reverse_macro_dvd (t j : ℕ) (h : t ≤ j) :
    2^t ∣ (lexStage j).reverse.length := by
  rw [List.length_reverse]
  exact lexStage_macro_dvd t j h

/-- Ordinary finite-state dimension is one for each binary normal
tape, independently of the pushdown lower bound. -/
theorem normal_fsDim_one (x : Tape) (hx : IsNormal x) :
    fsDim false x = 1 :=
  (finiteStateDimension_uniform_eq_one_iff_normal (by decide : 2 ≤ 2) x).2 hx

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.lexStage_length
#print axioms Agafonov.Algthermo.Storage.mirrorStage_length
#print axioms Agafonov.Algthermo.Storage.stageAssembly_succ
#print axioms Agafonov.Algthermo.Storage.stageAssembly_extend
#print axioms Agafonov.Algthermo.Storage.stageAssembly_length_ge
#print axioms Agafonov.Algthermo.Storage.concatenate_agrees_assembly
#print axioms Agafonov.Algthermo.Storage.concatenate_stage_symbol
#print axioms Agafonov.Algthermo.Storage.lexStageAssembly_length_ge
#print axioms Agafonov.Algthermo.Storage.mirrorStageAssembly_length_ge
#print axioms Agafonov.Algthermo.Storage.lexStageAssembly_last
#print axioms Agafonov.Algthermo.Storage.lexStage_macro_dvd
#print axioms Agafonov.Algthermo.Storage.lexStage_reverse_macro_dvd
#print axioms Agafonov.Algthermo.Storage.normal_fsDim_one
