module
public import Agafonov.Closing.Holzer2.PackedRotation
public import Agafonov.Holzer.UnaryRM
@[expose] public section

/-!
# Finite-control scans of circular digit sequences

Monien, *Two-way multihead automata over a one-letter alphabet*, Lemma 4.
The last-group marker stops the scan after each original group has
been moved through the low position exactly once.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- A sequence with its stop marker in the final group only. -/
inductive GroupTerminated {B : ℕ} (stop : Fin B → Bool) : List (Fin B) → Prop
  | last (d : Fin B) : stop d = true → GroupTerminated stop [d]
  | more (d : Fin B) (ds : List (Fin B)) :
      stop d = false → GroupTerminated stop ds → GroupTerminated stop (d :: ds)

/-- The result of a low-to-high scan with a finite update state
(Monien, Lemma 4). -/
def scanGroups {B : ℕ} {σ : Type} (update : σ → Fin B → Fin B × σ) :
    σ → List (Fin B) → List (Fin B) × σ
  | s, [] => ([], s)
  | s, d :: ds =>
    let result := update s d
    let rest := scanGroups update result.2 ds
    (result.1 :: rest.1, rest.2)

/-- One pass through the marked group sequence with two heads
(Monien, Lemma 4). -/
def scanPackedGroups {K B : ℕ} {σ : Type} [Fintype σ]
    (hB : 0 < B) (u s : Fin K) (stop : Fin B → Bool)
    (update : σ → Fin B → Fin B × σ) (state : σ) : HeadProg K σ :=
  .loop inferInstance (fun st => headBind (rotateGroup hB u s (update st)) fun out =>
    .ret (if stop out.1 then .inr out.2 else .inl out.2)) state

/-- A packed scan implements the left-to-right state update exactly
and restores the scratch position (Monien, Lemma 4). -/
theorem ct_scanPackedGroups {K B : ℕ} {σ : Type} [Fintype σ] {w : List Bool}
    (hB : 0 < B) (u s : Fin K) (hus : u ≠ s) (stop : Fin B → Bool)
    (update : σ → Fin B → Fin B × σ) {digits : List (Fin B)}
    (hdigits : GroupTerminated stop digits) (trail : List (Fin B))
    (hN : w.length = B ^ (digits.length + trail.length))
    (state : σ) (c : Fin K → ℕ)
    (hu : c u = packedGroups (digits ++ trail)) (hs : c s = 0) :
    CTr w (scanPackedGroups hB u s stop update state) c
      (fun out z => out = (scanGroups update state digits).2 ∧
        z u = packedGroups (trail ++ (scanGroups update state digits).1) ∧
        z s = 0 ∧ ∀ i, i ≠ u → i ≠ s → z i = c i) := by
  induction hdigits generalizing trail state c with
  | last d hd =>
    have hN' : w.length = B ^ (trail.length + 1) := by
      rw [hN, List.length_singleton, Nat.add_comm]
    unfold scanPackedGroups
    refine ct_loop_unfold _ _ _ _ (ct_bind
      (ct_rotateGroup hB u s hus (update state) d trail hN' c hu hs) ?_)
    intro out v _ ⟨ho, hv, hvs, hvf⟩
    rw [ho, hd, ite_eq_left rfl]
    exact ct_ret ⟨rfl, hv, hvs, hvf⟩
  | more d ds hd _ ih =>
    have hN' : w.length = B ^ ((ds ++ trail).length + 1) := by
      rw [hN, List.length_append, List.length_cons]
      congr 1
      omega
    unfold scanPackedGroups
    refine ct_loop_unfold _ _ _ _ (ct_bind
      (ct_rotateGroup hB u s hus (update state) d (ds ++ trail) hN' c hu hs) ?_)
    intro out v _ ⟨ho, hv, hvs, hvf⟩
    rw [ho, hd, ite_eq_right Bool.false_ne_true]
    apply ct_ret
    have hN'' : w.length = B ^ (ds.length + (trail ++ [(update state d).1]).length) := by
      rw [hN, List.length_cons, List.length_append, List.length_singleton]
      congr 1
      omega
    have hv' : v u = packedGroups (ds ++ (trail ++ [(update state d).1])) := by
      rw [← List.append_assoc]
      exact hv
    have hrec := ih (trail ++ [(update state d).1]) hN'' (update state d).2 v hv' hvs
    refine ct_weaken hrec ?_
    intro out z ⟨ho, hz, hzs, hzf⟩
    refine ⟨ho, ?_, hzs, fun i hiu his => (hzf i hiu his).trans (hvf i hiu his)⟩
    rw [hz, List.append_assoc]
    rfl


end Agafonov.Closing.Holzer2
