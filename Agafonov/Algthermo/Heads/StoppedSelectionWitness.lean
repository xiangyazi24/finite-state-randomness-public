module
public import Agafonov.Algthermo.Heads.SelectorPrefixGuard
public import Agafonov.Algthermo.SelectionFiniteDriver
@[expose] public section

/-!
# The stationary-tail branch of the selection witness

In the bounded-position case of *Selection-based multi-head
Kamae–Weiss* (§3.14.3), a one-head selector stores the stopped
trailer letter. Its guard checks the actual entrance prefix and
rejects any later proposed movement. Thus a proper witness for
the one-head cycle criterion follows the same stationary branch.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead
open scoped Classical

noncomputable section

/-- A finite read prefix determines the rule state and trailer position. -/
theorem selectionRun_congr_prefix {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x y : ℕ → Fin 2) (n : ℕ) (h : ∀ t<n, y t=x t) : R.run y n = R.run x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs := ih (fun t ht => h t (by omega))
    rw [SelectionRule.run,SelectionRule.run,hs,h n (by omega)]
    have ht (i : Fin 1) : (R.run x n).2 i ≤ n := by
      have H := (finiteSelectionDriver (by decide : 2 ≤ 2) R).position_le x n i
      change ((finiteSelectionDriver (by decide : 2 ≤ 2) R).run x n).2 i ≤ n at H
      rw [finiteSelectionDriver_run] at H
      exact H
    rw [show (fun i => y ((R.run x n).2 i)) = (fun i => x ((R.run x n).2 i)) from
      funext (fun i => h _ ((ht i).trans_lt (Nat.lt_succ_self n)))]

private def stationaryStep {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (a : Fin 2)
    (s : Fin q) (b : Fin 2) : Option (Fin q) :=
  let v := R.step s (fun _ => a,b)
  if v.2 0 then none else some v.1

private def stationaryGuard {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (M j : ℕ) : Selector (Fin 2) (GuardState M (Fin q)) :=
  entranceGuard x (fun n => R.accepts (R.run x n).1) (R.run x M).1
    (stationaryStep R (x j)) R.accepts

private theorem stationaryGuard_simulates {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x y : ℕ → Fin 2) (M j : ℕ) (hj : j<M) (hpre : ∀ t<M, y t=x t)
    (hstart : (R.run x M).2 0=j) :
    let S := stationaryGuard R x M j
    ((∀ n ≥ M, (R.run y n).2 0=j) ∨ (∀ n, S.run S.start (prefixList y n) ≠ none)) →
    (∀ n ≥ M, (R.run y n).2 0=j) ∧ selectorPhysicalFlag S y = adaptiveFlag R y := by
  intro S hsafe
  have hinitial (n : ℕ) (hn : n ≤ M) : R.run y n = R.run x n :=
    selectionRun_congr_prefix R x y n (fun t ht => hpre t (ht.trans_le hn))
  have hr (d : ℕ) :
      (R.run y (M+d)).2 0 = j ∧
      S.run S.start (prefixList y (M+d)) = some (Sum.inr (R.run y (M+d)).1) := by
    induction d with
    | zero =>
      rw [Nat.add_zero,hinitial M le_rfl]
      exact ⟨hstart,entranceGuard_after_prefix x y _ _ _ _ hpre⟩
    | succ d ih =>
      let n := M+d
      let v := R.step (R.run y n).1 (fun _ => x j,y n)
      have hactual : R.run y (n+1) = (v.1,fun _ => j+(v.2 0).toNat) := by
        rw [SelectionRule.run]
        have hp (i : Fin 1) : (R.run y n).2 i = j := by
          rw [Subsingleton.elim i (0 : Fin 1)]
          exact ih.1
        rw [show (fun i => y ((R.run y n).2 i)) = fun _ => x j from
          funext (fun i => by rw [hp i,hpre j hj])]
        change (v.1,fun i => (R.run y n).2 i + (v.2 i).toNat) = _
        congr 1
        funext i
        rw [Subsingleton.elim i (0 : Fin 1),hp 0]
      have hguard : S.run S.start (prefixList y (n+1)) = (if v.2 0 then none else some (Sum.inr v.1)) := by
        rw [AdaptiveMultiheadGambler.prefixList_snoc',Selector.run_append,ih.2]
        change (if v.2 0 then none else some v.1).map Sum.inr = _
        cases v.2 0 <;> simp
      have hmove : v.2 0 = false := by
        cases hv : v.2 0 with
        | false => rfl
        | true =>
          rcases hsafe with hpos | hnd
          · have h := hpos (n+1) (by dsimp [n]; omega)
            rw [hactual,hv,Bool.toNat_true] at h
            change j+1 = j at h
            omega
          · exact (hnd (n+1) (hguard.trans (by simp [hv]))).elim
      change (R.run y (n+1)).2 0 = j ∧
        S.run S.start (prefixList y (n+1)) = some (Sum.inr (R.run y (n+1)).1)
      rw [hactual,hguard,hmove]
      simp
  constructor
  · intro n hn
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (hr d).1
  · funext n
    apply propext
    by_cases hn : n < M
    · change selectorPhysicalFlag S y n ↔ R.accepts (R.run y n).1 = true
      rw [hinitial n hn.le]
      exact entranceGuard_flag_before x y _ _ _ _ n hn (fun t ht => hpre t (ht.trans hn))
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
      change S.keep (S.run S.start (prefixList y (M+d))) = true ↔ _
      rw [(hr d).2]
      rfl

/-- The exact one-head criterion implies the stationary-tail clause
of the prefix-preserving two-head witness. -/
theorem stationarySelectionWitness_of_cycle (hcycle : SelectorCycleStatement)
    {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2) (hx : DimensionNormal 2 x)
    (hp : PositiveDensity (adaptiveFlag R x)) (hbad : ¬ BoundedDiscrepancy (adaptiveFlag R x))
    (N j n : ℕ) (hpos : ∀ t ≥ N, (R.run x t).2 0 = j) :
    ∃ y, prefixList y n = prefixList x n ∧ AllHeadNormal y ∧
      PositiveDensity (adaptiveFlag R y) ∧ adim 2 {output y (adaptiveFlag R y)} < 1 ∧
      ∀ᶠ t : ℕ in atTop, (R.run x t).2 0 = j ∧ (R.run y t).2 0 = j := by
  let M := max n (max N (j+1))
  let S := stationaryGuard R x M j
  have hM : N ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hj : j<M := (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hm : (R.run x M).2 0=j := hpos M hM
  have hf : selectorPhysicalFlag S x = adaptiveFlag R x :=
    (stationaryGuard_simulates R x x M j hj (fun _ _ => rfl) hm
      (Or.inl (fun t ht => hpos t (hM.trans ht)))).2
  have hx' := selectorDimensionNormal_isNormal (by decide) (by decide : 0 < 2) x hx
  obtain ⟨y,hy,hyp,hyout⟩ := finiteSelector_witness_of_cycle S hcycle x hx'
    (by rwa [hf]) (by rwa [hf])
  have hnd : ∀ t, S.run S.start (prefixList y t) ≠ none :=
    entranceGuard_proper_live (M:=M) x y _ _ _ _ hyp
  have hpre : ∀ t<M, y t=x t :=
    entranceGuard_proper_prefix (M:=M) x y _ _ _ _ hyp
  obtain ⟨hmove,hflag⟩ := stationaryGuard_simulates R x y M j hj hpre hm (Or.inr hnd)
  refine ⟨y,?_,hy,by rwa [← hflag],?_,?_⟩
  · unfold prefixList
    exact congrArg List.ofFn (funext (fun i => hpre i.val (i.isLt.trans_le (le_max_left _ _))))
  · rw [← hflag]
    exact lt_of_le_of_ne (adim_le_one (by decide) (by decide) _) hyout
  · filter_upwards [eventually_ge_atTop M] with t ht
    exact ⟨hpos t (hM.trans ht),hmove t ht⟩

end
end Agafonov.Algthermo.Heads
