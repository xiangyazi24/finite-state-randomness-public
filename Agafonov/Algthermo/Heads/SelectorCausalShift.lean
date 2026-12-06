module
public import Agafonov.Algthermo.Heads.CausalRootCylinders
@[expose] public section

/-!
# Restarting the selector at a consumed-source boundary

The source transport in *Selection-based multi-head Kamae–Weiss*
(§3.9.2–3) restarts the selector at a prescribed physical cut. Its
selected and discarded streams shift by their separate counts,
so the next part depends only on those offsets and the reached state.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal

/-- Restarting the causal tape shifts each source by the number of
coordinates already consumed from that source. -/
theorem selectorCausalWord_append_boundary {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (y z : ℕ → Fin 2) (N n : ℕ) :
    let u := selectorCausalWord S s y z N
    let k := (S.select s u).length
    selectorCausalWord S s y z (N+n) = u ++
      selectorCausalWord S (S.run s u) (fun j => y (k+j)) (fun j => z (N-k+j)) n := by
  intro u k
  have hk : k ≤ N := by
    have h := S.select_length_le s u
    rw [show u.length = N from selectorCausalWord_length S s y z N] at h
    exact h
  induction n with
  | zero => simp [u,selectorCausalWord]
  | succ n ih =>
      let s' := S.run s u
      let ys := fun j => y (k+j)
      let zs := fun j => z (N-k+j)
      let w := selectorCausalWord S s' ys zs n
      have hkeep : S.keep (S.run s (u++w)) = S.keep (S.run s' w) := by
        rw [Selector.run_append]
      have hsel : (S.select s (u++w)).length = k+(S.select s' w).length := by
        rw [Selector.select_append,List.length_append]
      have hdis : (u++w).length-(S.select s (u++w)).length = N-k+(w.length-(S.select s' w).length) := by
        rw [List.length_append,show u.length = N from selectorCausalWord_length S s y z N,hsel]
        have hkw := S.select_length_le s' w
        omega
      have hletter : selectorCausalLetter S s y z (u++w) = selectorCausalLetter S s' ys zs w := by
        unfold selectorCausalLetter
        rw [hkeep,hdis,hsel]
      rw [Nat.add_succ,selectorCausalWord,ih]
      change (u++w)++[selectorCausalLetter S s y z (u++w)] =
        u++(w++[selectorCausalLetter S s' ys zs w])
      rw [hletter,List.append_assoc]

/-- Distinct selected roots and distinct discarded roots, disjoint
from one another, give the independent fair-input cylinder law. -/
theorem selectorCausalWord_root_uniform {q : ℕ} {I : Type*}
    (S : Selector (Fin 2) (Fin q)) (s : Fin q) (a b : ℕ → I)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (x : ℕ → Fin 2) (n : ℕ) :
    fairRootLaw I {ω | selectorCausalWord S s (ω ∘ a) (ω ∘ b) n = prefixList x n} =
      ((2 : ℝ≥0∞)⁻¹)^n := by
  classical
  simp_rw [← selectorQueryWord_eq_causalWord]
  exact causalRootCylinder_uniform (selectorQueryIndex S s a b) x n
    (selectorQueryIndex_injective S s a b n (fun _ _ _ _ h => ha h)
      (fun _ _ _ _ h => hb h) (fun i j _ _ => hab i j) x)

end Agafonov.Algthermo.Heads
