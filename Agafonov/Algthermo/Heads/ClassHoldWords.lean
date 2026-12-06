module
public import Agafonov.Algthermo.Heads.ClassAdvanceWords
public import Agafonov.Algthermo.Heads.TrialDensityBounds
public import Agafonov.Algthermo.SelectorGapSpeed
@[expose] public section

/-!
# Finite trials forcing a hold in a closed class

The movement cone of *Selection-based multi-head Kamae–Weiss*
(§3.14.5) uses a common finite side word. For every entering
state, one fixed leader word guides the trajectory to a designated
hold edge. The trial length and all words depend on the class.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead
open scoped Classical

private theorem freePath_trailerWalk {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) (v : Fin q × Fin b)
    (w : List (Fin b × Fin b)) : ∃ u z : List (Fin b),
    TrailerWalk G v u z (w.foldl (trailerFreeTransition G) v) := by
  induction w generalizing v with
  | nil => exact ⟨[],[],TrailerWalk.nil v⟩
  | cons a w ih =>
      obtain ⟨u,z,h⟩ := trailerFreeTransition_walk G v a
      obtain ⟨u',z',h'⟩ := ih (trailerFreeTransition G v a)
      exact ⟨u++u',z++z',trailerWalk_append h h'⟩

private theorem trialWord_initial {α : Type*} (x : ℕ → α) (u v : List α)
    (h : prefixList x (u++v).length = u++v) : prefixList x u.length = u := by
  have H := prefix_add x u.length v.length
  rw [← List.length_append,h] at H
  exact (List.append_inj H.symm (prefix_length x u.length)).1

/-- A common side word and state-indexed leader words force a visit
to a prescribed vertex before the trial horizon on every run in the class.
The leader letter at the visit can also be prescribed. -/
theorem closedClass_hasVertexTrial {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (C : Finset (Fin q × Fin b)) (hC : ClosedLetterClass (trailerFreeTransition G) C)
    (v : Fin q × Fin b) (hv : v ∈ C) (a : Fin b) (ha : (trailerVertexStep G v a).2 0 = true)
    (u : Fin q × Fin b) (hu : u ∈ C) (c : Fin b) :
    ∃ L M : ℕ, ∃ U : List (Fin b), ∃ W : Fin q → Fin M → Fin b,
      U.length = L+1 ∧ 0 < M ∧
      ∀ x n, (∀ j, trailerVertex G x (n+j) ∈ C) →
        prefixList (fun j => x (G.position x n 0+j)) (L+1) = U →
        (∀ i : Fin M, x (n+i.val) = W (G.betState x n) i) →
        ∃ j < M, trailerVertex G x (n+j) = u ∧ x (n+j) = c := by
  have hreach (r s : Fin q × Fin b) (hr : r ∈ C) (hs : s ∈ C) :
      ∃ y w : List (Fin b), TrailerWalk G r y w s := by
    obtain ⟨w,hw⟩ := hC.2.2 r hr s hs
    rw [← hw]
    exact freePath_trailerWalk G r w
  have hadv (r : Fin q × Fin b) (hr : r ∈ C) (d : Fin b) :
      ∃ w : List (Fin b), ∃ s : Fin q, TrailerWalk G r [d] w (s,d) := by
    obtain ⟨y,w,hw⟩ := hreach r v hr hv
    have H := trailerWalk_append hw (TrailerWalk.advance (G:=G) a d ha (TrailerWalk.nil _))
    exact trailerWalk_oneAdvance H (by simp) d
  obtain ⟨U,M,_,hU⟩ := exists_common_trailer_word G (fun r => r ∈ C) u hadv
    (fun r hr => hreach r u hr hu) u.2
  choose w side extra z hzlen hzside hzpath hzlast using hU
  let W' (s : Fin q) := (w s++[c])++List.replicate (M-(w s).length) c
  have hlen (s : Fin q) : (W' s).length = M+1 := by
    simp only [W',List.length_append,List.length_singleton,List.length_replicate]
    have H := hzlen s
    omega
  let W (s : Fin q) (i : Fin (M+1)) : Fin b := (W' s).get (Fin.cast (hlen s).symm i)
  have hW (s : Fin q) : List.ofFn (W s) = W' s := by
    apply List.ext_getElem
    · simp [hlen s]
    · intro i _ _
      simp only [List.getElem_ofFn,W,Fin.val_cast,List.get_eq_getElem]
  refine ⟨U.length,M+1,u.2::U,W,by simp,Nat.succ_pos _,?_⟩
  intro x n hclass hside hlead
  let s := G.betState x n
  have hside' : prefixList (fun j => x (G.position x n 0+j)) ((u.2::U).length) = u.2::U := hside
  have ha₀ : x (G.position x n 0) = u.2 := by
    have H := trialWord_initial _ [u.2] U hside'
    change prefixList (fun j => x (G.position x n 0+j)) (0+1) = [u.2] at H
    rw [AdaptiveMultiheadGambler.prefixList_snoc',prefix_zero,List.nil_append,Nat.add_zero] at H
    exact List.singleton_inj.mp H
  have hv₀ : trailerVertex G x n = (s,u.2) := Prod.ext rfl ha₀
  have hsuf : prefixList (fun j => x (G.position x n 0+j)) (u.2::side s).length = u.2::side s := by
    rw [hzside s] at hside'
    exact trialWord_initial _ (u.2::side s) (extra s) hside'
  have hlead' : prefixList (fun i => x (n+i)) (W' s).length = W' s := by
    rw [hlen]
    exact (congrArg List.ofFn (funext hlead)).trans (hW s)
  have hwhole : prefixList (fun i => x (n+i)) (w s++[c]).length = w s++[c] :=
    trialWord_initial _ (w s++[c]) _ hlead'
  have hfirst := trialWord_initial (fun i => x (n+i)) (w s) [c] hwhole
  have hcurrent : x (n+(w s).length) = c := by
    rw [List.length_append,List.length_singleton,AdaptiveMultiheadGambler.prefixList_snoc',hfirst] at hwhole
    exact List.singleton_inj.mp (List.append_inj hwhole rfl).2
  have hreal := (trailerWalk_realized G x (hzpath s) n hv₀ hsuf hfirst).1
  have hzmem := hclass (w s).length
  rw [hreal] at hzmem
  have htarget : z s = u := (hzlast s).resolve_right (fun h => h hzmem)
  exact ⟨(w s).length,Nat.lt_succ_of_le (hzlen s),hreal.trans htarget,hcurrent⟩

/-- A common side word and state-indexed leader words force a hold before
the fixed trial horizon on every trajectory staying in the class. -/
theorem closedClass_hasHoldTrial {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (C : Finset (Fin q × Fin b)) (hC : ClosedLetterClass (trailerFreeTransition G) C)
    (v : Fin q × Fin b) (hv : v ∈ C) (a : Fin b) (ha : (trailerVertexStep G v a).2 0 = true)
    (u : Fin q × Fin b) (hu : u ∈ C) (c : Fin b) (hc : (trailerVertexStep G u c).2 0 = false) :
    ∃ L M : ℕ, ∃ U : List (Fin b), ∃ W : Fin q → Fin M → Fin b,
      U.length = L+1 ∧ 0 < M ∧
      ∀ x n, (∀ j, trailerVertex G x (n+j) ∈ C) →
        prefixList (fun j => x (G.position x n 0+j)) (L+1) = U →
        (∀ i : Fin M, x (n+i.val) = W (G.betState x n) i) →
        ∃ j < M, trailerAdvance G x (n+j) = false := by
  obtain ⟨L,M,U,W,hU,hM,htrial⟩ := closedClass_hasVertexTrial G C hC v hv a ha u hu c
  refine ⟨L,M,U,W,hU,hM,?_⟩
  intro x n hclass hside hlead
  obtain ⟨j,hj,hvertex,hletter⟩ := htrial x n hclass hside hlead
  refine ⟨j,hj,?_⟩
  rw [← show (trailerVertexStep G (trailerVertex G x (n+j)) (x (n+j))).2 0 =
    trailerAdvance G x (n+j) from congrArg (fun p => p.2 0) (trailerVertexStep_actual G x _),
    hvertex,hletter]
  exact hc

/-- Once the gap can hold the side-word buffer, a closed class with
both an advance and a hold gives uniform positive speeds of both clocks. -/
theorem closedClass_uniformMotionCone {b q : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (C : Finset (Fin q × Fin b)) (hC : ClosedLetterClass (trailerFreeTransition G) C)
    (v : Fin q × Fin b) (hv : v ∈ C) (a : Fin b) (ha : (trailerVertexStep G v a).2 0 = true)
    (u : Fin q × Fin b) (hu : u ∈ C) (c : Fin b) (hc : (trailerVertexStep G u c).2 0 = false) :
    ∃ (ε : ℝ) (T : ℕ), 0 < ε ∧ ε ≤ 1/2 ∧ ∀ x, DimensionNormal 2 x → ∀ K,
      0 < K → G.position x K 0+T ≤ K → (∀ n ≥ K, trailerVertex G x n ∈ C) →
      ∀ᶠ n : ℕ in atTop, ε*(n : ℝ) ≤ G.position x n 0 ∧
        ε*(n : ℝ) ≤ (trailerGap G x n : ℝ) := by
  obtain ⟨A,hA,hadvance⟩ := closedClass_uniformAdvanceRate (by omega) G C hC v hv a ha
  obtain ⟨L,M,U,W,hU,hM,htrial⟩ := closedClass_hasHoldTrial G C hC v hv a ha u hu c hc
  let δ := A/(4*(b : ℝ)^U.length)
  let g := Real.log (trialBalance b M M false : ℝ)
  let e := |Real.log (trialBalance b M M true : ℝ)-g|
  let B := (δ*g/(M : ℝ))/(4*(2*e+1))
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hg : 0 < g := Real.log_pos (by exact_mod_cast trialBalance_good_gt_one hb hM)
  have he : 0 ≤ e := abs_nonneg _
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hB : 0 < B := by dsimp [B]; positivity
  let ε := min (min A B) (1/2 : ℝ)
  refine ⟨ε,L+1,lt_min (lt_min hA hB) (by norm_num),min_le_right _ _,?_⟩
  intro x hx K hK hfit hclass
  have hnx := dimensionNormal_isNormal hb x hx
  have hspeed := hadvance x hnx K hclass
  have hcan := trialCandidate_lowerRate hb G x hnx L K U hU A hA hspeed
  let V n := trailerAdvance G x n = false
  have hword (t : ℕ) (ht : trialCandidate G x L K U t)
      (h : ∀ i : Fin M, x (t+i.val) = W (G.betState x t) i) : ∃ j ≤ M, V (t+j) := by
    obtain ⟨j,hj,hm⟩ := htrial x t (fun j => hclass _ (ht.1.trans (Nat.le_add_right _ _))) ht.2.2 h
    exact ⟨j,hj.le,hm⟩
  have hvRate := trialTarget_lowerRate hb hM G x hx L K hK hfit U W V δ hδ hcan hword
  have hcount (n : ℕ) : retained V n = trailerGap G x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [retained_succ,ih,trailerGap_hold_step]
        by_cases h : trailerAdvance G x n = false <;> simp [V,h]
  have hεA : ε ≤ A := (min_le_left _ _).trans (min_le_left _ _)
  have hεB : ε ≤ B := (min_le_left _ _).trans (min_le_right _ _)
  filter_upwards [hspeed,hvRate] with n hn hn'
  change B*(n : ℝ) ≤ (retained V n : ℝ) at hn'
  rw [hcount] at hn'
  exact ⟨(mul_le_mul_of_nonneg_right hεA (Nat.cast_nonneg _)).trans hn,
    (mul_le_mul_of_nonneg_right hεB (Nat.cast_nonneg _)).trans hn'⟩

end Agafonov.Algthermo.Heads
