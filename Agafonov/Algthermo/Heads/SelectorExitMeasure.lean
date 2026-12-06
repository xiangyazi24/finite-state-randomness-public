module
public import Agafonov.Algthermo.Heads.SelectorExitReplay
public import Agafonov.Algthermo.Heads.SelectorRankTimes
@[expose] public section

/-!
# Capital tails through a fixed selector exit pair

The source-exit cylinder in *Selection-based multi-head
Kamae–Weiss* (§3.9.2) may reveal information about the observed
roots. Averaging the joint mass of those roots with the
disjoint cylinders gives the old-prefix mass times the Markov
bound, for each guessed interface.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Function MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

/-- Probability of a noncontact capital excess with one fixed
source exit and one fixed target entrance. -/
theorem selectorExitCapital_tail {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (s midEntry endEntry : Fin q) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (state : Fin r) (pos : Fin k → ℕ) (g : ℕ → ℕ) (initial base : List (Fin 2))
    (a R L t N m : ℕ) (hlag : L < g a) (hspace : a+2*g a < R)
    (hflat : ∀ j, a ≤ j → j ≤ R+L → g j = g a) (htN : t ≤ N) (hm : m ≤ 2*L)
    (hDE : t-2*(R-g a+L) ≤ N-2*R) (hbc : (S.select s base).length = 2*(R-g a))
    (T : ℝ) (hT : 0 < T) :
    let read := selectorCopyRoot S s g
    fairRootLaw SelectorCopyRoots {x | ∃ hole : List (Fin 2),
      t = base.length+hole.length ∧
      (S.select s (base++hole)).length = 2*(R-g a+L) ∧ S.run s (base++hole) = midEntry ∧
      freshQueryWord read x t = base++hole ∧
      (S.select s (freshQueryWord read x N)).length = 2*R ∧
      S.run s (freshQueryWord read x N) = endEntry ∧
      (∀ i j, pos i ≤ j → j ≤ pos i+m →
        j < initial.length+base.length ∨ initial.length+t ≤ j) ∧
      T ≤ (blockTrace G (initial++freshQueryWord read x N) state pos
        (prefixList (fun i => freshQueryTape read x (N+i)) m)).factors.prod} ≤
      fairRootLaw SelectorCopyRoots {x | freshQueryWord read x base.length = base} *
        ENNReal.ofReal (1/T) := by
  intro read
  let E₀ : Set (SelectorCopyRoots → Fin 2) := {x | freshQueryWord read x base.length = base}
  let D := t-2*(R-g a+L)
  let E := N-2*R
  let H := (g a-L)+(E-D)
  let O := {w : List (Fin 2) // t = base.length+w.length ∧
    (S.select s (base++w)).length = 2*(R-g a+L) ∧ S.run s (base++w) = midEntry}
  let stop (w : O) : Set (SelectorCopyRoots → Fin 2) :=
    {x | freshQueryWord read x (base++w.val).length = base++w.val}
  have hle (w : O) : stop w ⊆ E₀ := by
    intro x hx
    let tape := freshQueryTape read x
    have H := (freshQueryTape_word read x (base++w.val).length).trans hx
    rw [List.length_append,prefix_add] at H
    have hpre := (List.append_inj H (prefix_length _ _)).1
    exact (freshQueryTape_word read x base.length).symm.trans hpre
  by_cases he₀ : E₀.Nonempty
  · obtain ⟨ref,href⟩ := he₀
    let past := selectorExitPastReplay S midEntry g initial base ref R (g a) L t N
    let addr := selectorExitFreshRoot R (g a) L D E m
    let a₀ := selectorZoneSourceRoot R (g a) L
    let test (_ : Unit) := selectorExitCapitalTest S endEntry G state pos (p := L) (m := m) past T
    have hd : Pairwise (fun i j => Disjoint (stop i) (stop j)) := by
      intro u v hne
      apply Set.disjoint_left.mpr
      intro x hu hv
      have hl (w : O) : (base++w.val).length = t := by
        rw [List.length_append,← w.property.1]
      change freshQueryWord read x (base++u.val).length = base++u.val at hu
      change freshQueryWord read x (base++v.val).length = base++v.val at hv
      rw [hl] at hu hv
      exact hne (Subtype.ext (List.append_cancel_left (hu.symm.trans hv)))
    have htest := stoppedReplay_event_le E₀ (selectorCopyQueries S s g base)
      (selectorCopyCylinder_finite S s g base) stop (fun w => selectorCopyQueries S s g (base++w.val))
      (fun w => selectorCopyCylinder_finite S s g (base++w.val)) hle hd (fun _ => ()) a₀
      (selectorZoneSourceRoot_injective R (g a) L)
      (selectorZoneSourceRoot_unread S s g base R (g a) L hbc)
      (fun _ => addr) (fun _ => selectorExitFreshRoot_injective R (g a) L D E m hlag.le (by omega) hDE)
      (fun w => selectorExitFreshRoot_unread S s g (base++w.val) R (g a) L D E m
        hlag.le (by omega) hDE w.property.2.1 (by rw [List.length_append,← w.property.1,w.property.2.1]))
      (fun _ => selectorExitFreshRoot_ne_source R (g a) L D E m hlag.le (by omega)) test
    apply (measure_mono ?_).trans (htest.trans ?_)
    · rintro x ⟨hole,hcut,hkc,hks,hx,hnc,hns,hmiss,hcap⟩
      let w : O := ⟨hole,hcut,hkc,hks⟩
      have hstop : x ∈ stop w := by
        change freshQueryWord read x (base++hole).length = base++hole
        rw [List.length_append,← hcut]
        exact hx
      refine ⟨w,hstop,?_⟩
      have h := selectorExitReplay_agrees S s midEntry endEntry G state pos g initial base hole a R L t N m
        hlag hspace hflat htN hm hcut hbc hkc hks ref x href (hle w hstop) hx hnc hns hmiss
      change T ≤ (blockTrace G (past (fun i => x (addr (i.castAdd (L+m))))) state pos
        (selectorCopiedWord S endEntry (x ∘ a₀) (fun i => x (addr (i.natAdd H))))).factors.prod
      rw [← freshQueryTape_word read x N] at hcap
      exact hcap.trans_eq (congrArg List.prod h)
    · rw [mul_assoc]
      apply mul_le_mul_right
      simp only [Fintype.sum_unique,test]
      exact selectorExitCapitalTest_fraction S endEntry G state pos past hm T hT
  · have hz : {x | ∃ hole : List (Fin 2), t = base.length+hole.length ∧
        (S.select s (base++hole)).length = 2*(R-g a+L) ∧ S.run s (base++hole) = midEntry ∧
        freshQueryWord read x t = base++hole ∧ (S.select s (freshQueryWord read x N)).length = 2*R ∧
        S.run s (freshQueryWord read x N) = endEntry ∧
        (∀ i j, pos i ≤ j → j ≤ pos i+m →
          j < initial.length+base.length ∨ initial.length+t ≤ j) ∧
        T ≤ (blockTrace G (initial++freshQueryWord read x N) state pos
          (prefixList (fun i => freshQueryTape read x (N+i)) m)).factors.prod} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hole,hcut,hkc,hks,hx,_⟩
      let w : O := ⟨hole,hcut,hkc,hks⟩
      have hstop : x ∈ stop w := by
        change freshQueryWord read x (base++hole).length = base++hole
        rwa [List.length_append,← hcut]
      exact he₀ ⟨x,hle w hstop⟩
    rw [hz,measure_empty]
    exact zero_le

/-- The same fixed-boundary capital estimate with the earlier
stopping word allowed to vary. The stopping cylinders are disjoint,
so their total mass is at most one. -/
theorem selectorExitCapital_tail_atRank {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (s midEntry endEntry : Fin q) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (state : Fin r) (pos : Fin k → ℕ) (g : ℕ → ℕ) (initial : List (Fin 2))
    (a R L t N m : ℕ) (hL : 0 < L) (hlag : L < g a) (hspace : a+2*g a < R)
    (hflat : ∀ j, a ≤ j → j ≤ R+L → g j = g a) (htN : t ≤ N) (hm : m ≤ 2*L)
    (T : ℝ) (hT : 0 < T) :
    let read := selectorCopyRoot S s g
    fairRootLaw SelectorCopyRoots {x | ∃ z, selectorCopyAtRank S s g x (2*(R-g a)) z ∧
      (S.select s (freshQueryWord read x t)).length = 2*(R-g a+L) ∧
      S.run s (freshQueryWord read x t) = midEntry ∧
      (S.select s (freshQueryWord read x N)).length = 2*R ∧
      S.run s (freshQueryWord read x N) = endEntry ∧
      (∀ i j, pos i ≤ j → j ≤ pos i+m → j < initial.length+z ∨ initial.length+t ≤ j) ∧
      T ≤ (blockTrace G (initial++freshQueryWord read x N) state pos
        (prefixList (fun i => freshQueryTape read x (N+i)) m)).factors.prod} ≤ ENNReal.ofReal (1/T) := by
  intro read
  let μ := fairRootLaw SelectorCopyRoots
  let Y (x : SelectorCopyRoots → Fin 2) := freshQueryTape read x
  let U := {v : List (Fin 2) // selectorRankStop S s (2*(R-g a)) v}
  let C (v : U) : Set (SelectorCopyRoots → Fin 2) :=
    {x | freshQueryWord read x v.val.length = v.val}
  let A (v : U) : Set (SelectorCopyRoots → Fin 2) :=
    {x | ∃ hole : List (Fin 2), t = v.val.length+hole.length ∧
      (S.select s (v.val++hole)).length = 2*(R-g a+L) ∧ S.run s (v.val++hole) = midEntry ∧
      freshQueryWord read x t = v.val++hole ∧
      (S.select s (freshQueryWord read x N)).length = 2*R ∧
      S.run s (freshQueryWord read x N) = endEntry ∧
      (∀ i j, pos i ≤ j → j ≤ pos i+m →
        j < initial.length+v.val.length ∨ initial.length+t ≤ j) ∧
      T ≤ (blockTrace G (initial++freshQueryWord read x N) state pos
        (prefixList (fun i => Y x (N+i)) m)).factors.prod}
  have hlen (x : SelectorCopyRoots → Fin 2) (n : ℕ) : (freshQueryWord read x n).length = n := by
    rw [← freshQueryTape_word,prefix_length]
  have hsub :
      {x | ∃ z, selectorCopyAtRank S s g x (2*(R-g a)) z ∧
        (S.select s (freshQueryWord read x t)).length = 2*(R-g a+L) ∧
        S.run s (freshQueryWord read x t) = midEntry ∧
        (S.select s (freshQueryWord read x N)).length = 2*R ∧
        S.run s (freshQueryWord read x N) = endEntry ∧
        (∀ i j, pos i ≤ j → j ≤ pos i+m → j < initial.length+z ∨ initial.length+t ≤ j) ∧
        T ≤ (blockTrace G (initial++freshQueryWord read x N) state pos
          (prefixList (fun i => Y x (N+i)) m)).factors.prod} ⊆ ⋃ v, A v := by
    rintro x ⟨z,hz,hkt,hst,hkn,hsn,hmiss,hcap⟩
    let u : U := ⟨freshQueryWord read x z,hz⟩
    have hlow : z ≤ t := by
      have hh := selectorRankStop_take_exists S s (freshQueryWord read x t) (2*(R-g a))
        (by rw [hkt]; omega)
      obtain ⟨j,hj,hstop⟩ := hh
      rw [hlen] at hj
      have H := prefix_add (Y x) j (t-j)
      rw [Nat.add_sub_of_le hj.le,freshQueryTape_word read x t,freshQueryTape_word read x j] at H
      rw [H,List.take_left' (hlen x j)] at hstop
      have ht : selectorCopyAtRank S s g x (2*(R-g a)) j := hstop
      have he := selectorCopyAtRank_unique S s g x _ j z ht hz
      omega
    let hole := prefixList (fun i => Y x (z+i)) (t-z)
    have H := prefix_add (Y x) z (t-z)
    rw [Nat.add_sub_of_le hlow,freshQueryTape_word read x t,freshQueryTape_word read x z] at H
    change freshQueryWord read x t = u.val++hole at H
    have hcut : t = u.val.length+hole.length := by rw [hlen,prefix_length]; omega
    have hk : (S.select s (u.val++hole)).length = 2*(R-g a+L) := H ▸ hkt
    have hs : S.run s (u.val++hole) = midEntry := H ▸ hst
    exact Set.mem_iUnion.mpr ⟨u,hole,hcut,hk,hs,H,hkn,hsn,by simpa only [u,hlen] using hmiss,hcap⟩
  have hA (v : U) : μ (A v) ≤ μ (C v)*ENNReal.ofReal (1/T) := by
    by_cases hDE : t-2*(R-g a+L) ≤ N-2*R
    · exact selectorExitCapital_tail S s midEntry endEntry G state pos g initial v.val
        a R L t N m hlag hspace hflat htN hm hDE v.property.1 T hT
    · have he : A v = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hole,_,hk,_,hx,hN,_,_,_⟩
        have hcut := prefix_add (Y x) t (N-t)
        rw [Nat.add_sub_of_le htN,freshQueryTape_word read x N,freshQueryTape_word read x t,hx] at hcut
        let tail := prefixList (fun i => Y x (t+i)) (N-t)
        have hcut' : freshQueryWord read x N = (v.val++hole)++tail := hcut
        rw [hcut',Selector.select_append,List.length_append,hk] at hN
        have ht := S.select_length_le (S.run s (v.val++hole)) tail
        rw [prefix_length] at ht
        omega
      rw [he,measure_empty]
      exact zero_le
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := by
    intro u v h
    apply Set.disjoint_left.mpr
    intro x hu hv
    have H := Set.disjoint_left.mp (selectorRankStop_cylinders_disjoint S s _ u.val v.val
      u.property v.property (fun e => h (Subtype.ext e)))
    exact H ((freshQueryTape_word _ _ _).trans hu) ((freshQueryTape_word _ _ _).trans hv)
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hsum : (∑' v, μ (C v)) ≤ 1 := by
    rw [← measure_iUnion hd (fun v => measurableSet_of_finite_root_read
      (selectorCopyQueries S s g v.val) (C v) (selectorCopyCylinder_finite S s g v.val))]
    calc
      _ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  calc
    _ ≤ μ (⋃ v, A v) := measure_mono hsub
    _ ≤ ∑' v, μ (A v) := measure_iUnion_le _
    _ ≤ ∑' v, μ (C v)*ENNReal.ofReal (1/T) := tsum_le_tsum hA
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right]
      simpa only [one_mul] using mul_le_mul_left hsum (ENNReal.ofReal (1/T))

end
end Agafonov.Algthermo.Heads
