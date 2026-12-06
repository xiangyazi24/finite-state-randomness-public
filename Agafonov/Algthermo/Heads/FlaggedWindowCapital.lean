module
public import Agafonov.Algthermo.Heads.ConditionalReplay
public import Agafonov.Algthermo.Heads.FlaggedRootWindows
public import Agafonov.Algthermo.Heads.FairRootPredictable
@[expose] public section

/-!
# The non-contact capital bound on the flag-and-copy source

For a fixed configuration in the input of Theorem E of
*Selection-based multi-head Kamae–Weiss* (§3.7.2), freeze the old
flags and the data in the old read windows. When every possible
leader word has fresh data roots, its joint event has the fair
word mass times the old-view mass.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical

noncomputable section

/-- The flag-and-copy construction on one fair product space. -/
def flaggedRootTape (g : ℕ → ℕ) (z : FlagCopyRoots → Fin 2) : ℕ → Fin 2 :=
  flaggedCopyTape (copyFlags z)
    (rankCopyTape g (fun j => z (Sum.inr (Sum.inl (Sum.inl j))))
      (fun j => z (Sum.inr (Sum.inl (Sum.inr j)))))
    (fun j => z (Sum.inr (Sum.inr j)))

private theorem flaggedRootTape_even (g : ℕ → ℕ) (z : FlagCopyRoots → Fin 2) (j : ℕ) :
    flaggedRootTape g z (2*j) = copyFlags z j :=
  flaggedCopyTape_even _ _ _ j

private theorem flaggedRootTape_odd (g : ℕ → ℕ) (z : FlagCopyRoots → Fin 2) (j : ℕ) :
    flaggedRootTape g z (2*j+1) = copyData g z j :=
  flaggedCopyTape_data_root g z j

/-- Data-pair indices whose odd cells are present in the old windows. -/
def flaggedPastData {k : ℕ} (N L : ℕ) (p : Fin k → ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun j => 2*j+1 ∈ oldReadWindow (2*N) (2*L) p)

private theorem copyData_measurable (g : ℕ → ℕ) (t : ℕ) :
    Measurable (fun z : FlagCopyRoots → Fin 2 => copyData g z t) := by
  let Q := (Finset.range (t+1)).image (Sum.inl : ℕ → FlagCopyRoots)
  let R (z : FlagCopyRoots → Fin 2) : FlagCopyRoots := Sum.inr (flaggedPairRoot g (copyFlags z) t)
  have hR (S : Set FlagCopyRoots) : MeasurableSet (R ⁻¹' S) := by
    apply measurableSet_of_finite_root_read Q
    intro z z' h
    have he (u : ℕ) (hu : u ≤ t) : copyFlags z u = copyFlags z' u :=
      h (Sum.inl u) (Finset.mem_image.mpr ⟨u,Finset.mem_range.mpr (by omega),rfl⟩)
    have hroot : flaggedPairRoot g (copyFlags z) t = flaggedPairRoot g (copyFlags z') t := by
      unfold flaggedPairRoot
      have hc (m : ℕ) (hm : m ≤ t) :
          retained (fun j => copyFlags z j = 1) m =
            retained (fun j => copyFlags z' j = 1) m := by
        induction m with
        | zero => simp [retained]
        | succ m ih => rw [retained_succ,retained_succ,ih (by omega),he m (by omega)]
      rw [he t le_rfl,hc t le_rfl]
    change (R z ∈ S ↔ R z' ∈ S)
    rw [show R z = R z' from congrArg Sum.inr hroot]
  intro S hS
  have he : (fun z : FlagCopyRoots → Fin 2 => copyData g z t) ⁻¹' S =
      ⋃ i : FlagCopyRoots, (R ⁻¹' {i}) ∩ ((fun z => z i) ⁻¹' S) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨R z,rfl,h⟩
    · rintro ⟨i,hi,h⟩
      change z (R z) ∈ S
      rwa [hi]
  rw [he]
  exact MeasurableSet.iUnion (fun i => (hR {i}).inter
    (measurable_pi_apply i hS))

/-- The normalized block multiplier exceeds `T` on an eligible
non-contact block with probability at most `1/T`. The eligibility
test uses only the preceding flags, and the freshness condition is
required for every continuation of those flags. -/
theorem flaggedWindow_blockTrace_tail (g : ℕ → ℕ) (N L : ℕ)
    {q k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin q) k) (s : Fin q)
    (p : Fin k → ℕ) (T : ℝ) (hT : 0 < T) (eligible : (Fin N → Fin 2) → Prop)
    (hroots : ∀ f : ℕ → Fin 2, eligible (fun i : Fin N => f i.val) →
      Function.Injective (fun j : Fin L => flaggedPairRoot g f (N+j.val)) ∧
      ∀ i : ↥(flaggedPastData N L p), ∀ j : Fin L,
        flaggedPairRoot g f i.val ≠ flaggedPairRoot g f (N+j.val)) :
    fairRootLaw FlagCopyRoots {z | eligible (fun i : Fin N => copyFlags z i.val) ∧
      T ≤ (blockTrace G (prefixList (flaggedRootTape g z) (2*N)) s p
        (prefixList (fun t => flaggedRootTape g z (2*N+t)) (2*L))).factors.prod} ≤
      ENNReal.ofReal (1/T) := by
  let O := flaggedPastData N L p
  let V := oldReadWindow (2*N) (2*L) p
  let X (z : FlagCopyRoots → Fin 2) : (Fin N → Fin 2) × (O → Fin 2) :=
    (fun i => copyFlags z i.val,fun i => copyData g z i.val)
  have hX : Measurable X :=
    (Measurable.of_eval (fun i => measurable_pi_apply (Sum.inl i.val))).prodMk
      (Measurable.of_eval (fun i => copyData_measurable g i.val))
  have hO (i : ℕ) (hi : i ∈ O) : i < N :=
    Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hV (i : V) : i.val < 2*N :=
    Finset.mem_range.mp (Finset.mem_filter.mp i.property).1
  let view (v : (Fin N → Fin 2) × (O → Fin 2)) (i : V) :=
    if hi : i.val%2=0 then v.1 ⟨i.val/2,by have := hV i; omega⟩
    else
      v.2 ⟨i.val/2,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hV i; omega),
        by convert i.property using 1; omega⟩⟩
  have hv (z : FlagCopyRoots → Fin 2) (i : V) : view (X z) i = flaggedRootTape g z i.val := by
    have ht : i.val = 2*(i.val/2) ∨ i.val = 2*(i.val/2)+1 := by omega
    rcases ht with h | h
    · have he : i.val%2=0 := by omega
      simp only [view,dite_eq_left he,X]
      exact (flaggedRootTape_even g z (i.val/2)).symm.trans (congrArg (flaggedRootTape g z) h.symm)
    · have he : i.val%2≠0 := by omega
      simp only [view,dite_eq_right he,X]
      exact (flaggedRootTape_odd g z (i.val/2)).symm.trans (congrArg (flaggedRootTape g z) h.symm)
  apply blockTrace_tail_of_eligible_view (fairRootLaw FlagCopyRoots) (flaggedRootTape g)
    X hX (fun v => eligible v.1) G s p (2*N) (2*L) T hT view hv
  intro v hel w
  let f (t : ℕ) :=
    if ht : t < N then v.1 ⟨t,ht⟩
    else if ht' : t < N+L then w ⟨2*(t-N),by omega⟩ else 0
  let val (j : Fin L) := w ⟨2*j.val+1,by have := j.isLt; omega⟩
  have hf (i : Fin N) : f i.val = v.1 i := dite_eq_left i.isLt
  have hfnew (j : Fin L) : f (N+j.val) = w ⟨2*j.val,by have := j.isLt; omega⟩ := by
    simp only [f,dite_eq_right (by omega : ¬ N+j.val < N),
      dite_eq_left (Nat.add_lt_add_left j.isLt N),Nat.add_sub_cancel_left]
  have ho (z : FlagCopyRoots → Fin 2) :
      X z = v ↔ (∀ t < N, copyFlags z t = f t) ∧ ∀ i : O, copyData g z i.val = v.2 i := by
    change (Prod.mk _ _ = v) ↔ _
    cases v with
    | mk v₁ v₂ =>
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨fun t ht => (congrFun h₁ ⟨t,ht⟩).trans (hf ⟨t,ht⟩).symm,congrFun h₂⟩
      · rintro ⟨h₁,h₂⟩
        exact ⟨funext (fun i => (h₁ i.val i.isLt).trans (hf i)),funext h₂⟩
  have hm (z : FlagCopyRoots → Fin 2) :
      (X z = v ∧ (fun i : Fin (2*L) => flaggedRootTape g z (2*N+i.val)) = w) ↔
      (∀ t < N+L, copyFlags z t = f t) ∧ (∀ i : O, copyData g z i.val = v.2 i) ∧
        (∀ j : Fin L, copyData g z (N+j.val) = val j) := by
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨hold,hd⟩ := (ho z).1 hx
      refine ⟨?_,hd,?_⟩
      · intro t ht
        by_cases hn : t < N
        · exact hold t hn
        · let j : Fin L := ⟨t-N,by omega⟩
          have hnj : N+j.val=t := by dsimp [j]; omega
          have H := congrFun hy ⟨2*j.val,by have := j.isLt; omega⟩
          change flaggedRootTape g z (2*N+2*j.val) = _ at H
          rw [show 2*N+2*j.val = 2*(N+j.val) by omega,flaggedRootTape_even,← hfnew j,hnj] at H
          exact H
      · intro j
        have H := congrFun hy ⟨2*j.val+1,by have := j.isLt; omega⟩
        change flaggedRootTape g z (2*N+(2*j.val+1)) = _ at H
        rw [show 2*N+(2*j.val+1) = 2*(N+j.val)+1 by omega,flaggedRootTape_odd] at H
        exact H
    · rintro ⟨hflags,hd,hdnew⟩
      refine ⟨(ho z).2 ⟨fun t ht => hflags t (by omega),hd⟩,?_⟩
      funext i
      let j : Fin L := ⟨i.val/2,by have := i.isLt; omega⟩
      have hrepr : i.val=2*j.val ∨ i.val=2*j.val+1 := by dsimp [j]; omega
      rcases hrepr with h | h
      · change flaggedRootTape g z (2*N+i.val) = w i
        rw [show 2*N+i.val=2*(N+j.val) by omega,flaggedRootTape_even,
          hflags (N+j.val) (Nat.add_lt_add_left j.isLt _),hfnew]
        exact congrArg w (Fin.ext h.symm)
      · change flaggedRootTape g z (2*N+i.val) = w i
        rw [show 2*N+i.val=2*(N+j.val)+1 by omega, flaggedRootTape_odd, hdnew j]
        exact congrArg w (Fin.ext h.symm)
  have ⟨hi,hd⟩ := hroots f (by simpa only [funext hf] using hel)
  have hm' : {z : FlagCopyRoots → Fin 2 | X z = v ∧
      (fun i : Fin (2*L) => flaggedRootTape g z (2*N+i.val)) = w} =
      {z | (∀ t < N+L, copyFlags z t = f t) ∧
        (∀ i : O, copyData g z i.val = v.2 i) ∧
        (∀ j : Fin L, copyData g z (N+j.val) = val j)} := Set.ext hm
  have ho' : {z : FlagCopyRoots → Fin 2 | X z = v} =
      {z | (∀ t < N, copyFlags z t = f t) ∧
        ∀ i : O, copyData g z i.val = v.2 i} := Set.ext ho
  rw [hm',ho']
  exact flaggedPairWindow_mass g N L O hO f v.2 val hi hd

end
end Agafonov.Algthermo.Heads
