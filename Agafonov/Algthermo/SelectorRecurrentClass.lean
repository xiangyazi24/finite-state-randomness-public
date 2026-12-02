import Agafonov.Algthermo.SelectorMotionCases
import Agafonov.Algthermo.AdaptiveStateDensity
import Agafonov.Algthermo.SelectionRanks

/-!
# Closed recurrent classes of adaptive selectors

When both clocks diverge, a recurrent free vertex cannot have an
unused edge to a nonrecurrent vertex. Common side words and finite
leader trials detect such an exit with an exponential capital gain.
This establishes closure of the class of vertices actually recurrent
on a full-dimensional tape.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

/-- A vertex of the two-head free graph is recurrent on the actual tape. -/
def trailerRecurrentVertex {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (v : Fin q × Fin b) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, trailerVertex G x n = v

/-- The free transition allows an arbitrary next side letter on an advance. -/
def trailerFreeTransition {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (v : Fin q × Fin b) (a : Fin b × Fin b) : Fin q × Fin b :=
  let z := trailerVertexStep G v a.1
  (z.1, if z.2 0 then a.2 else v.2)

/-- Every free edge is represented by a legal finite side/leader walk. -/
theorem trailerFreeTransition_walk {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (v : Fin q × Fin b) (a : Fin b × Fin b) :
    ∃ u w : List (Fin b), TrailerWalk G v u w (trailerFreeTransition G v a) := by
  cases hm : (trailerVertexStep G v a.1).2 0 with
  | false =>
      refine ⟨[], [a.1], ?_⟩
      have H := TrailerWalk.hold (G := G) (v := v) a.1 hm
        (TrailerWalk.nil (G := G) ((trailerVertexStep G v a.1).1, v.2))
      simpa [trailerFreeTransition, hm] using H
  | true =>
      refine ⟨[a.2], [a.1], ?_⟩
      have H := TrailerWalk.advance (G := G) (v := v) a.1 a.2 hm
        (TrailerWalk.nil (G := G) ((trailerVertexStep G v a.1).1, a.2))
      simpa [trailerFreeTransition, hm] using H

/-- Two actually recurrent vertices communicate by a finite walk. -/
theorem trailerRecurrentVertex_reaches {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (v r : Fin q × Fin b)
    (hv : trailerRecurrentVertex G x v)
    (hr : trailerRecurrentVertex G x r) :
    ∃ u w : List (Fin b), TrailerWalk G v u w r := by
  obtain ⟨n, _, hn⟩ := hv 0
  obtain ⟨m, hnm, hm⟩ := hr n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  obtain ⟨u, w, hw, _, _⟩ := actualTrailerWalk G x n k
  rw [hn, hm] at hw
  exact ⟨u, w, hw⟩

/-- With an unbounded trailer, every recurrent vertex admits a walk
to the next side cell with any specified letter at that cell. -/
theorem trailerRecurrentVertex_advance {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b)
    (hun : ∀ K, ∃ n, K ≤ G.position x n 0)
    (v : Fin q × Fin b) (hv : trailerRecurrentVertex G x v)
    (c : Fin b) :
    ∃ w : List (Fin b), ∃ t : Fin q, TrailerWalk G v [c] w (t,c) := by
  obtain ⟨n, _, hn⟩ := hv 0
  obtain ⟨m, hm⟩ := hun (G.position x n 0 + 1)
  have hnm : n ≤ m := by
    apply le_of_not_gt
    intro h
    have hp : G.position x m 0 ≤ G.position x n 0 :=
      trailerPosition_monotone G x h.le
    exact (Nat.not_succ_le_self (G.position x n 0)) (hm.trans hp)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  obtain ⟨u, w, hw, hp, _⟩ := actualTrailerWalk G x n k
  have hu : u ≠ [] := by
    intro he
    rw [he, List.length_nil] at hp
    omega
  rw [hn] at hw
  exact trailerWalk_oneAdvance hw hu c

/-- After a finite time every actual free vertex is recurrent. -/
theorem trailerRecurrentVertex_eventually {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) :
    ∃ N, ∀ n ≥ N, trailerRecurrentVertex G x (trailerVertex G x n) :=
  eventually_recurrentValue (trailerVertex G x)

/-- A predicate false from some time onward cannot have positive lower density. -/
private theorem recurrentClass_noDensity (P : ℕ → Prop) (N : ℕ)
    (h : ∀ n ≥ N, ¬ P n) : ¬ PositiveDensity P := by
  classical
  intro hp
  obtain ⟨n, hn⟩ := positiveDensity_retained_unbounded P hp N
  have hle : retained P n ≤ N := by
    unfold retained
    calc
      _ ≤ (Finset.range N).card := by
        apply Finset.card_le_card
        intro j hj
        apply Finset.mem_range.mpr
        apply lt_of_not_ge
        intro hjN
        exact h j hjN (Finset.mem_filter.mp hj).2
      _ = N := Finset.card_range _
  exact (not_le_of_gt hn) hle

/-- A finite observed initial segment of a concatenation is its first word. -/
private theorem steeringWord_first {A : Type*}
    (y : ℕ → A) (u v : List A)
    (h : prefixList y (u ++ v).length = u ++ v) :
    prefixList y u.length = u := by
  have he : prefixList y u.length ++
      prefixList (fun j => y (u.length + j)) v.length = u ++ v := by
    rw [← prefix_add]
    simpa only [List.length_append] using h
  exact (List.append_inj he (prefix_length y u.length)).1

/-- If every recurrent vertex can reach a specified nonrecurrent
vertex, there is a common nonempty side word and a finite leader
trial for each controller state. A matching trial must visit a
nonrecurrent vertex, even if it leaves the recurrent set earlier. -/
theorem trailerExit_steering {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b)
    (hun : ∀ K, ∃ n, K ≤ G.position x n 0)
    (target : Fin q × Fin b) (htarget : ¬ trailerRecurrentVertex G x target)
    (hreach : ∀ v, trailerRecurrentVertex G x v →
      ∃ u w : List (Fin b), TrailerWalk G v u w target)
    (a : Fin b) :
    ∃ U : List (Fin b), ∃ M : ℕ, U ≠ [] ∧ 0 < M ∧
      ∀ s : Fin q, ∃ w : List (Fin b), w.length = M ∧
        ∀ n, G.betState x n = s →
          prefixList (fun j => x (G.position x n 0 + j)) U.length = U →
          prefixList (fun j => x (n + j)) M = w →
          ∃ j ≤ M, ¬ trailerRecurrentVertex G x (trailerVertex G x (n+j)) := by
  classical
  let E := trailerRecurrentVertex G x
  obtain ⟨U, M, hM, hU⟩ :=
    exists_common_trailer_word G E target
      (trailerRecurrentVertex_advance G x hun) hreach a
  refine ⟨a :: U, M, by simp, hM, ?_⟩
  intro s
  obtain ⟨w, u, rest, r, hwlen, hsideEq, hw, hbad⟩ := hU s
  let W := w ++ List.replicate (M - w.length) a
  have hW : W.length = M := by
    simp only [W, List.length_append, List.length_replicate]
    omega
  refine ⟨W, hW, ?_⟩
  intro n hs hside hlead
  let y := fun j : ℕ => x (G.position x n 0 + j)
  have hfirst : prefixList y ([a] : List (Fin b)).length = [a] :=
    steeringWord_first y [a] U hside
  have ha : x (G.position x n 0) = a := by
    have hsingle : prefixList y 1 = [a] := hfirst
    rw [AdaptiveMultiheadGambler.prefixList_snoc' y 0, prefix_zero, List.nil_append] at hsingle
    exact List.singleton_inj.mp hsingle
  have hv : trailerVertex G x n = (s,a) := Prod.ext hs ha
  have hwhole :
      prefixList y ((a :: u) ++ rest).length = (a :: u) ++ rest := by
    rw [hsideEq] at hside
    simpa only [List.cons_append] using hside
  have hside' := steeringWord_first y (a :: u) rest hwhole
  have hleadWhole : prefixList (fun j => x (n + j)) W.length = W := by
    rw [hW]
    exact hlead
  have hlead' := steeringWord_first (fun j => x (n+j))
    w (List.replicate (M-w.length) a) hleadWhole
  have hr := (trailerWalk_realized G x hw n hv hside' hlead').1
  refine ⟨w.length, hwlen, ?_⟩
  rw [hr]
  rcases hbad with he | he
  · rw [he]
    exact htarget
  · exact he

/-- On a full-dimensional tape with diverging trailer and gap, an
edge leaving the actual recurrent set would give a winning trial
gambler. Thus every free successor of a recurrent vertex recurs. -/
theorem trailerRecurrentVertex_closed {b q : ℕ} (hb : 2 ≤ b)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (hx : DimensionNormal 2 x)
    (hun : ∀ K, ∃ n, K ≤ G.position x n 0)
    (hgap : ¬ ∃ B, ∀ n, trailerGap G x n ≤ B)
    (v : Fin q × Fin b) (hv : trailerRecurrentVertex G x v)
    (a : Fin b × Fin b) :
    trailerRecurrentVertex G x (trailerFreeTransition G v a) := by
  classical
  let target := trailerFreeTransition G v a
  change trailerRecurrentVertex G x target
  by_cases ht : trailerRecurrentVertex G x target
  · exact ht
  · exfalso
    have hreach (r : Fin q × Fin b) (hr : trailerRecurrentVertex G x r) :
        ∃ u w : List (Fin b), TrailerWalk G r u w target := by
      obtain ⟨u,w,hw⟩ := trailerRecurrentVertex_reaches G x r v hr hv
      obtain ⟨u',w',hw'⟩ := trailerFreeTransition_walk G v a
      exact ⟨u++u',w++w',trailerWalk_append hw hw'⟩
    obtain ⟨U,M,hU,hM,hsteer⟩ :=
      trailerExit_steering G x hun target ht hreach v.2
    choose w hwlen hw using hsteer
    let W (s : Fin q) (i : Fin M) : Fin b :=
      (w s).get (Fin.cast (hwlen s).symm i)
    have hword (s : Fin q) : List.ofFn (W s) = w s := by
      apply List.ext_getElem
      · simp [hwlen s]
      · intro i hi hj
        simp [W]
    let L := U.length-1
    have hUlen : U.length = L+1 := by
      have hlen : 0 < U.length := by
        cases U with
        | nil => exact (hU rfl).elim
        | cons a us => exact Nat.succ_pos us.length
      dsimp [L]
      omega
    obtain ⟨K₀,hK₀⟩ := unboundedMonotoneClock (trailerGap_monotone G x)
      hgap (L+1)
    let K := max K₀ 1
    have hK : 0 < K := Nat.zero_lt_one.trans_le (le_max_right _ _)
    have hfit : G.position x K 0+(L+1) ≤ K := by
      have h := hK₀ K (le_max_left _ _)
      change L+1 ≤ K-G.position x K 0 at h
      have hp := G.position_le x K 0
      omega
    let V : ℕ → Prop := fun n =>
      ¬ trailerRecurrentVertex G x (trailerVertex G x n)
    obtain ⟨N,hN⟩ := trailerRecurrentVertex_eventually G x
    have hsparse : ¬ PositiveDensity V :=
      recurrentClass_noDensity V N (fun n hn hbad => hbad (hN n hn))
    have hd : PositiveDensity (trialCandidate G x L K U) :=
      trailerWindowArrival_positiveDensity hb G x
        (dimensionNormal_isNormal hb x hx) hun L K U hUlen
    have hmatch : ∀ t, trialCandidate G x L K U t →
        (∀ j : Fin M, x (t+j.val) = W (G.betState x t) j) →
        ∃ j ≤ M, V (t+j) := by
      intro t ht' hlead
      have hside : prefixList (fun j => x (G.position x t 0+j)) U.length = U := by
        rw [hUlen]
        exact ht'.2.2
      have hlead' : prefixList (fun j => x (t+j)) M = w (G.betState x t) := by
        calc
          _ = List.ofFn (W (G.betState x t)) := congrArg List.ofFn (funext hlead)
          _ = _ := hword _
      exact hw (G.betState x t) t rfl hside hlead'
    obtain ⟨r,H,hgain⟩ := trialCandidates_exponentialGain hb hM G x L K hK
      hfit U W V hsparse hd hmatch
    have hlt : adim 2 {x} < 1 :=
      adim_lt_one_of_adaptiveExponentialGain (h:=2) hb (by decide) H x hgain
    change adim 2 {x} = 1 at hx
    rw [hx] at hlt
    exact (lt_irrefl (1 : ℝ)) hlt

/-- Label the actual free edge by the leader symbol and the newly
observed trailer symbol. The latter is ignored on a hold edge. -/
def selectorFreeLabel {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (n : ℕ) : Fin 2 × Fin 2 :=
  (x n, x ((R.run x (n+1)).2 0))

/-- Reading the actual free labels reproduces the free-graph vertices. -/
theorem selectorFreeLabel_walk {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (n m : ℕ) :
    (prefixList (fun j => selectorFreeLabel R x (n+j)) m).foldl
      (freeSelectorStep R) (selectorFreeState R x n) =
        selectorFreeState R x (n+m) := by
  induction m with
  | zero =>
      rw [prefix_zero, List.foldl_nil, Nat.add_zero]
  | succ m ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc', List.foldl_append, ih]
      change freeSelectorStep R (selectorFreeState R x (n+m))
        (selectorFreeLabel R x (n+m)) = selectorFreeState R x (n+m+1)
      exact (selectorFreeState_succ R x (n+m)).symm

/-- The free graph of an actual full-dimensional selector run
with diverging clocks has a reached closed communicating class.
Its members are precisely the actually recurrent free vertices. -/
theorem selectorFreeClass_closed {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (hx : DimensionNormal 2 x)
    (hun : ∀ K : ℕ, ∃ n, K ≤ (R.run x n).2 0)
    (hgap : ¬ ∃ B : ℕ, ∀ n, n - (R.run x n).2 0 ≤ B) :
    ∃ C : Finset (Fin q × Fin 2), ClosedLetterClass (freeSelectorStep R) C ∧
      (∀ v, v ∈ C ↔ ∀ K : ℕ, ∃ n ≥ K, selectorFreeState R x n = v) ∧
      ∃ N, ∀ n ≥ N, selectorFreeState R x n ∈ C := by
  classical
  let G := finiteSelectionDriver (b:=2) (by decide) R
  have hrun (n : ℕ) : G.run x n = R.run x n :=
    finiteSelectionDriver_run (by decide) R x n
  have hv (n : ℕ) : trailerVertex G x n = selectorFreeState R x n :=
    congrArg (fun st : Fin q × (Fin 1 → ℕ) => (st.1,x (st.2 0))) (hrun n)
  have hG : ∀ K, ∃ n, K ≤ G.position x n 0 := by
    intro K
    obtain ⟨n,hn⟩ := hun K
    refine ⟨n,?_⟩
    change K ≤ (G.run x n).2 0
    rw [hrun]
    exact hn
  have hGgap : ¬ ∃ B, ∀ n, trailerGap G x n ≤ B := by
    rintro ⟨B,hB⟩
    apply hgap
    refine ⟨B,?_⟩
    intro n
    have h := hB n
    change n-(G.run x n).2 0 ≤ B at h
    rw [hrun] at h
    exact h
  let C := Finset.univ.filter (fun v : Fin q × Fin 2 =>
    ∀ K : ℕ, ∃ n ≥ K, selectorFreeState R x n = v)
  have hm (v : Fin q × Fin 2) :
      v ∈ C ↔ ∀ K : ℕ, ∃ n ≥ K, selectorFreeState R x n = v := by
    simp [C]
  obtain ⟨N,hN⟩ := selectorFreeState_eventually_recurrent R x
  have hlate (n : ℕ) (hn : N ≤ n) : selectorFreeState R x n ∈ C :=
    (hm _).2 (hN n hn)
  refine ⟨C,⟨⟨selectorFreeState R x N,hlate N le_rfl⟩,?_,?_⟩,hm,N,hlate⟩
  · intro v hvc a
    have hr : trailerRecurrentVertex G x v := by
      intro K
      obtain ⟨n,hn,he⟩ := (hm v).1 hvc K
      exact ⟨n,hn,(hv n).trans he⟩
    have ht := trailerRecurrentVertex_closed (by decide : 2 ≤ 2)
      G x hx hG hGgap v hr a
    apply (hm _).2
    intro K
    obtain ⟨n,hn,he⟩ := ht K
    refine ⟨n,hn,?_⟩
    exact (hv n).symm.trans he
  · intro v hvc r hrc
    obtain ⟨n,_,hn⟩ := (hm v).1 hvc N
    obtain ⟨m,hnm,hm'⟩ := (hm r).1 hrc n
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hnm
    refine ⟨prefixList (fun j => selectorFreeLabel R x (n+j)) d,?_⟩
    rw [← hn, selectorFreeLabel_walk]
    exact hm'

/-- A reached closed class on a proper run contains a retained vertex. -/
theorem selectorFreeClass_has_accepting {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (C : Finset (Fin q × Fin 2)) (N : ℕ)
    (hC : ∀ n ≥ N, selectorFreeState R x n ∈ C)
    (hp : PositiveDensity (adaptiveFlag R x)) :
    ∃ v ∈ C, R.accepts v.1 = true := by
  classical
  by_cases h : ∃ n ≥ N, adaptiveFlag R x n
  · obtain ⟨n,hn,ha⟩ := h
    exact ⟨selectorFreeState R x n,hC n hn,ha⟩
  · exfalso
    apply recurrentClass_noDensity (adaptiveFlag R x) N _ hp
    intro n hn ha
    exact h ⟨n,hn,ha⟩

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.trailerFreeTransition_walk
#print axioms Agafonov.Algthermo.trailerRecurrentVertex_reaches
#print axioms Agafonov.Algthermo.trailerRecurrentVertex_advance
#print axioms Agafonov.Algthermo.trailerRecurrentVertex_eventually
#print axioms Agafonov.Algthermo.trailerExit_steering
#print axioms Agafonov.Algthermo.trailerRecurrentVertex_closed
#print axioms Agafonov.Algthermo.selectorFreeLabel_walk
#print axioms Agafonov.Algthermo.selectorFreeClass_closed
#print axioms Agafonov.Algthermo.selectorFreeClass_has_accepting
