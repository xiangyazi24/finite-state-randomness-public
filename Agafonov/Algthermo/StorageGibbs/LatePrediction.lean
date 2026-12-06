module
public import Agafonov.Algthermo.StorageGibbs.ReadScores
public import Agafonov.Algthermo.StorageGibbs.LexComputability
public import Agafonov.Algthermo.StorageGibbs.StorageCost
public import Agafonov.Algthermo.FiniteTurnControl
@[expose] public section

/-!
# Late snapshots of a counter predictor

When silent computation reaches the next read state, the reached
configuration is the late snapshot of the frozen storage semantics.
This is the trace condition used in Proposition 7.4 of the
half-barrier paper.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage
open scoped BigOperators

noncomputable section

/-- A nonsilent configuration reached at a fixed input rank is the
unique late snapshot at that rank. -/
theorem snapshot_eq_of_stable_trace {C : Type} (M : Control C) (w : Word)
    {t r : ℕ} {c : C} (ht : M.trace w t = some (c,r)) (hc : M.silent c = false) :
    M.snapshot .late w r = some c := by
  apply M.snapshot_eq_first_candidate .late w r t c ht (fun _ => hc)
  rintro j ⟨d,hj,hd⟩
  by_contra h
  have hle : j+1 ≤ t := by omega
  obtain ⟨d',r',he⟩ := M.trace_exists_before w hle ht
  rcases M.trace_adjacent_cases w j d d' r r' hj he with hs | hr
  · simp [hd rfl] at hs
  · obtain ⟨_,_,_,_,hr'⟩ := hr
    have hmono := M.trace_rank_order w hle he ht
    omega

/-- Stable read configurations for every finite input give totality of
late snapshots, including the snapshot after its last letter. -/
theorem defined_of_stable_traces {C : Type} {M : Control C}
    (cfg : ℕ → C) (hstable : ∀ n, M.silent (cfg n) = false)
    (htrace : ∀ w r, r ≤ w.length → ∃ t, M.trace w t = some (cfg r,r)) :
    ∀ w, M.Defined .late w := by
  intro w n hn
  obtain ⟨t,ht⟩ := htrace w n hn
  rw [snapshot_eq_of_stable_trace M w ht (hstable n)]
  rfl

/-- A late predictor whose stable configuration carries the next
correct wager gives mass one on each predicted prefix. -/
theorem mass_eq_one_of_stable_traces {C : Type} {M : Control C}
    (cfg : ℕ → C) (hstable : ∀ n, M.silent (cfg n) = false)
    (htrace : ∀ w r, r ≤ w.length → ∃ t, M.trace w t = some (cfg r,r))
    (bet : C → Wager) (x : Tape) (hw : ∀ n, (bet (cfg n)).weight (x n) = 1) :
    ∀ n, mass M .late bet (prefixList x n) = 1 := by
  intro n
  unfold mass
  rw [ite_eq_left (defined_of_stable_traces cfg hstable htrace _)]
  apply Finset.prod_eq_one
  intro r _
  obtain ⟨t, ht⟩ := htrace (prefixList x n) r.val r.isLt.le
  rw [snapshot_eq_of_stable_trace M _ ht (hstable r.val)]
  have hread : (prefixList x n).get r = x r.val :=
    List.getElem_ofFn (f := fun i : Fin n => x i) r.isLt
  simp only [Option.map_some, Option.getD_some, hread]
  exact_mod_cast hw r.val

/-- If every computable tape has a perfect two-counter predictor, the
computable lexicographic normal tape witnesses the zero best constant. -/
theorem counterBestConstant_of_perfect
    (h : ∀ x : Tape, Computable (fun n => (x n).val) →
      ∃ G : CounterGambler 2, ∀ n, G.wordMass (prefixList x n) = 1) :
    bestConstant (counterMasses 2 false) = 0 := by
  obtain ⟨G,hG⟩ := h lexTape lexTape_computable
  have hm : G.wordMass ∈ counterMasses 2 false := ⟨G,rfl,by simp⟩
  exact bestConstant_zero_of_normal lexTape_isNormal
    (dimension_zero_of_perfectPrediction hm hG false)

end

end Agafonov.Algthermo.StorageGibbs
