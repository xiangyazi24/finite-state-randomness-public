module
public import Agafonov.Algthermo.SelectorFreeCycles
public import Agafonov.Algthermo.SelectorNormalRuns
public import Agafonov.NivenWindowCounting
@[expose] public section

/-!
# Leader words forcing an advance in a closed class

The movement cone of *Selection-based multi-head Kamae–Weiss*
(§3.14.5) takes one leader word whose occurrence forces progress
from every entrance vertex of a closed free class containing an
advance. Normal word counts then give a classwise lower speed.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead
open scoped BigOperators Classical

private def holdStep {b q : ℕ} (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (u : Option (Fin q × Fin b)) (a : Fin b) : Option (Fin q × Fin b) :=
  u.bind (fun v => let s := trailerVertexStep G v a
    if s.2 0 then none else some (s.1,v.2))

private theorem holdStep_none {b q : ℕ} (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (w : List (Fin b)) : w.foldl (holdStep G) none = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

private theorem holdWord_free {b q : ℕ} (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (w : List (Fin b × Fin b)) (v : Fin q × Fin b) :
    (w.map Prod.fst).foldl (holdStep G) (some v) = none ∨
      (w.map Prod.fst).foldl (holdStep G) (some v) = some (w.foldl (trailerFreeTransition G) v) := by
  induction w generalizing v with
  | nil => exact Or.inr rfl
  | cons a w ih =>
      by_cases hm : (trailerVertexStep G v a.1).2 0 = true
      · exact Or.inl (by simpa [holdStep,hm] using holdStep_none G (w.map Prod.fst))
      · simpa [holdStep,trailerFreeTransition,hm] using
          ih (trailerFreeTransition G v a)

private theorem holdWord_closed {b q : ℕ} (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (C : Finset (Fin q × Fin b)) (hC : ClosedLetterClass (trailerFreeTransition G) C)
    (w : List (Fin b)) {v r : Fin q × Fin b} (hv : v ∈ C)
    (h : w.foldl (holdStep G) (some v) = some r) : r ∈ C := by
  induction w generalizing v with
  | nil => have he : v = r := Option.some.inj h; exact he ▸ hv
  | cons a w ih =>
      by_cases hm : (trailerVertexStep G v a).2 0 = true
      · simp [holdStep,hm,holdStep_none] at h
      · have hstep := hC.2.1 v hv (a,v.2)
        apply ih (v := trailerFreeTransition G v (a,v.2)) hstep
        simpa [holdStep,trailerFreeTransition,hm] using h

/-- Some positive-length leader word forces an advance from every
vertex in a specified closed class that contains an advance. -/
theorem closedClass_hasAdvanceWord {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (C : Finset (Fin q × Fin b)) (hC : ClosedLetterClass (trailerFreeTransition G) C)
    (u : Fin q × Fin b) (hu : u ∈ C) (a : Fin b) (ha : (trailerVertexStep G u a).2 0 = true) :
    ∃ w : List (Fin b), 0 < w.length ∧ ∀ (x : ℕ → Fin b) n,
      trailerVertex G x n ∈ C → prefixList (fun i => x (n+i)) w.length = w →
      G.position x n 0 < G.position x (n+w.length) 0 := by
  have hav (v : Fin q × Fin b) (hv : v ∈ C) : ∃ w : List (Fin b),
      w.foldl (holdStep G) (some v) = none := by
    obtain ⟨l,hl⟩ := hC.2.2 v hv u hu
    refine ⟨l.map Prod.fst++[a],?_⟩
    rw [List.foldl_append]
    rcases holdWord_free G l v with h | h <;> simp [h,holdStep,hl,ha]
  have hbuild (S : Finset (Fin q × Fin b)) (hS : S ⊆ C) : ∃ w : List (Fin b),
      ∀ v ∈ S, w.foldl (holdStep G) (some v) = none := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert v S hv ih =>
        have hvC := hS (Finset.mem_insert_self v S)
        obtain ⟨w,hw⟩ := ih (fun r hr => hS (Finset.mem_insert_of_mem hr))
        cases hp : w.foldl (holdStep G) (some v) with
        | none =>
            refine ⟨w,?_⟩
            intro r hr
            rcases Finset.mem_insert.mp hr with rfl | hr
            · exact hp
            · exact hw r hr
        | some z =>
            obtain ⟨w',hw'⟩ := hav z (holdWord_closed G C hC w hvC hp)
            refine ⟨w++w',?_⟩
            intro r hr
            rw [List.foldl_append]
            rcases Finset.mem_insert.mp hr with rfl | hr
            · rwa [hp]
            · rw [hw r hr,holdStep_none]
  obtain ⟨w,hw⟩ := hbuild C (Finset.Subset.refl C)
  have hwpos : 0 < w.length := by
    cases w with
    | nil => exact (by simpa using hw u hu : False).elim
    | cons _ _ => simp
  refine ⟨w,hwpos,?_⟩
  intro x n hv hword
  have hreal (k : ℕ) (hk : G.position x (n+k) 0 = G.position x n 0) :
      (prefixList (fun i => x (n+i)) k).foldl (holdStep G) (some (trailerVertex G x n)) =
        some (trailerVertex G x (n+k)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
        have hnk : n+k ≤ n+(k+1) := by omega
        have hp : G.position x (n+k) 0 = G.position x n 0 := le_antisymm
          ((trailerPosition_monotone G x hnk).trans_eq hk)
          (trailerPosition_monotone G x (Nat.le_add_right _ _))
        have hstep := trailerVertex_position_succ G x (n+k)
        rw [show n+k+1 = n+(k+1) by omega,hk,hp] at hstep
        have hm : (trailerVertexStep G (trailerVertex G x (n+k)) (x (n+k))).2 0 = false := by
          cases he : (trailerVertexStep G (trailerVertex G x (n+k)) (x (n+k))).2 0
          · rfl
          · rw [he,Bool.toNat_true] at hstep
            omega
        rw [AdaptiveMultiheadGambler.prefixList_snoc',List.foldl_append,ih hp]
        have hs := trailerVertex_state_succ G x (n+k)
        rw [show n+k+1 = n+(k+1) by omega] at hs
        have ht : (trailerVertex G x (n+(k+1))).2 = (trailerVertex G x (n+k)).2 := by
          exact congrArg x (hk.trans hp.symm)
        simp [holdStep,hm,← hs,← ht]
  by_contra! hno
  have he := hreal w.length (le_antisymm hno
    (trailerPosition_monotone G x (Nat.le_add_right _ _)))
  rw [hword,hw _ hv] at he
  cases he

private theorem trailerAdvance_windowSum {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) (x : ℕ → Fin b) (N L : ℕ) :
    G.position x N 0+(∑ j ∈ Finset.range L, (trailerAdvance G x (N+j)).toNat) =
      G.position x (N+L) 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ,← Nat.add_assoc,ih,Nat.add_succ,trailerPosition_succ]

/-- A class containing an advance has a positive lower trailer speed
uniform over normal runs which eventually stay in that class. -/
theorem closedClass_uniformAdvanceRate {b q : ℕ} (hb : 0 < b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (C : Finset (Fin q × Fin b)) (hC : ClosedLetterClass (trailerFreeTransition G) C)
    (u : Fin q × Fin b) (hu : u ∈ C) (a : Fin b) (ha : (trailerVertexStep G u a).2 0 = true) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, IsNormal x → ∀ N,
      (∀ n ≥ N, trailerVertex G x n ∈ C) →
      ∀ᶠ n : ℕ in atTop, δ*(n : ℝ) ≤ G.position x n 0 := by
  obtain ⟨w,hw,hforce⟩ := closedClass_hasAdvanceWord G C hC u hu a ha
  let L := w.length
  let D := 4*(b : ℝ)^L*(L : ℝ)
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr hw
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1/D,by positivity,?_⟩
  intro x hx N hxc
  let y := fun i => x (N+i)
  have hy : IsNormal y := (selectorNormal_shift_iff hb x N).mpr hx
  obtain ⟨K,hK⟩ := hy w 2 (by decide)
  have hcount (m : ℕ) : blockCount y w m ≤ L*G.position x (N+(m+L)) 0 := by
    let f (j : ℕ) := (trailerAdvance G x (N+j)).toNat
    have hrow (i : ℕ) : blockIndicator y w i ≤ ∑ j ∈ Finset.range L, f (i+j) := by
      unfold blockIndicator
      split
      · rename_i he
        have he' : prefixList (fun j => x ((N+i)+j)) L = w := by
          simpa only [y,Nat.add_assoc] using (beq_iff_eq.mp he)
        have H := hforce x (N+i) (hxc _ (Nat.le_add_right _ _)) he'
        change G.position x (N+i) 0 < G.position x (N+i+L) 0 at H
        have Hsum := trailerAdvance_windowSum G x (N+i) L
        have hsum : 1 ≤ ∑ j ∈ Finset.range L, (trailerAdvance G x ((N+i)+j)).toNat := by omega
        simpa only [f,Nat.add_assoc] using hsum
      · exact Nat.zero_le _
    rw [blockCount_eq_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range L, f (i+j) := Finset.sum_le_sum (fun i _ => hrow i)
      _ ≤ L*∑ j ∈ Finset.range (m+L), f j := sum_sliding_windows_le f m L
      _ ≤ _ := by
        apply Nat.mul_le_mul_left
        have H := trailerAdvance_windowSum G x N (m+L)
        exact (Nat.le_add_left _ _).trans_eq H
  filter_upwards [eventually_ge_atTop (2*(N+L+K+1))] with n hn
  let m := n-(N+L)
  have hm : K ≤ m := by dsimp [m]; omega
  have hmn : N+(m+L) = n := by dsimp [m]; omega
  have hlower : n ≤ 2*m := by dsimp [m]; omega
  have H := (hK m hm).2
  have hcountR : (blockCount y w m : ℝ) ≤ (L : ℝ)*G.position x n 0 := by
    rw [← hmn]
    exact_mod_cast hcount m
  have hbase : (m : ℝ) ≤ 2*((b : ℝ)^L*(blockCount y w m : ℝ)) := by
    have hnat : m ≤ 2*(b^L*blockCount y w m) := by dsimp [L]; omega
    exact_mod_cast hnat
  rw [one_div,mul_comm,← div_eq_mul_inv]
  apply (div_le_iff₀ hD).2
  calc
    (n : ℝ) ≤ 2*(m : ℝ) := by exact_mod_cast hlower
    _ ≤ 2*(2*((b : ℝ)^L*(blockCount y w m : ℝ))) := by gcongr
    _ ≤ 2*(2*((b : ℝ)^L*((L : ℝ)*G.position x n 0))) := by gcongr
    _ = _ := by dsimp [D]; ring

end Agafonov.Algthermo.Heads
