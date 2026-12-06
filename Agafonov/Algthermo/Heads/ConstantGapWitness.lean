module
public import Agafonov.Algthermo.Heads.StoppedSelectionWitness
@[expose] public section

/-!
# The constant-gap branch of the selection witness

In the bounded-gap case of *Selection-based multi-head Kamae–Weiss*
(§3.14.3), the one-head continuation stores a fixed input suffix.
Its guard checks the entrance prefix and rejects moves that would
increase the gap. A proper witness therefore continues the actual
constant-gap branch, with the original selection flags.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Filter Multihead
open scoped Classical

noncomputable section

private def gapBuffer (x : ℕ → Fin 2) (d n : ℕ) (i : Fin d) : Fin 2 := x (n-d+i.val)

private def gapObserve {d : ℕ} (buf : Fin d → Fin 2) (b : Fin 2) : Fin 2 :=
  if h : 0<d then buf ⟨0,h⟩ else b

private def gapShift {d : ℕ} (buf : Fin d → Fin 2) (b : Fin 2) (i : Fin d) : Fin 2 :=
  if hi : i.val+1<d then buf ⟨i.val+1,hi⟩ else b

private theorem gapObserve_eq (x : ℕ → Fin 2) (d n : ℕ) :
    gapObserve (gapBuffer x d n) (x n) = x (n-d) := by
  by_cases hd : 0<d
  · simp [gapObserve,gapBuffer,hd]
  · have he : d=0 := by omega
    subst d
    simp [gapObserve]

private theorem gapShift_eq (x : ℕ → Fin 2) (d n : ℕ) (hn : d≤n) :
    gapShift (gapBuffer x d n) (x n) = gapBuffer x d (n+1) := by
  funext i
  have hi := i.isLt
  by_cases h : i.val+1<d
  · simp only [gapShift,dite_eq_left h,gapBuffer]
    congr 1
    omega
  · simp only [gapShift,dite_eq_right h,gapBuffer]
    congr 1
    omega

private def gapGuardStep {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (d : ℕ)
    (s : Fin q × (Fin d → Fin 2)) (b : Fin 2) : Option (Fin q × (Fin d → Fin 2)) :=
  let v := R.step s.1 (fun _ => gapObserve s.2 b,b)
  if v.2 0 then some (v.1,gapShift s.2 b) else none

private def gapGuard {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (M d : ℕ) : Selector (Fin 2) (GuardState M (Fin q × (Fin d → Fin 2))) :=
  entranceGuard x (fun n => R.accepts (R.run x n).1) ((R.run x M).1,gapBuffer x d M)
    (gapGuardStep R d) (fun s => R.accepts s.1)

private theorem gapGuard_simulates {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x y : ℕ → Fin 2) (M d : ℕ) (hd : d ≤ M) (hpre : ∀ t<M, y t=x t)
    (hstart : (R.run x M).2 0=M-d) :
    let S := gapGuard R x M d
    ((∀ n ≥ M, (R.run y n).2 0=n-d) ∨ (∀ n, S.run S.start (prefixList y n) ≠ none)) →
    (∀ n ≥ M, (R.run y n).2 0=n-d) ∧ selectorPhysicalFlag S y = adaptiveFlag R y := by
  intro S hsafe
  have hbuffer : gapBuffer y d M = gapBuffer x d M := by
    funext i
    exact hpre _ (by have := i.isLt; omega)
  have hr (e : ℕ) :
      (R.run y (M+e)).2 0=M+e-d ∧
      S.run S.start (prefixList y (M+e)) =
        some (Sum.inr ((R.run y (M+e)).1,gapBuffer y d (M+e))) := by
    induction e with
    | zero =>
      rw [Nat.add_zero,selectionRun_congr_prefix R x y M hpre,hbuffer]
      exact ⟨hstart,entranceGuard_after_prefix x y _ _ _ _ hpre⟩
    | succ e ih =>
      let n := M+e
      let v := R.step (R.run y n).1 (fun _ => y (n-d),y n)
      have hdn : d ≤ n := hd.trans (Nat.le_add_right _ _)
      have hactual : R.run y (n+1) = (v.1,fun _ => n-d+(v.2 0).toNat) := by
        rw [SelectionRule.run]
        have hp (i : Fin 1) : (R.run y n).2 i = n-d := by
          rw [Subsingleton.elim i (0 : Fin 1)]
          exact ih.1
        rw [show (fun i => y ((R.run y n).2 i)) = fun _ => y (n-d) from
          funext (fun i => by rw [hp i])]
        change (v.1,fun i => (R.run y n).2 i + (v.2 i).toNat) = _
        congr 1
        funext i
        rw [Subsingleton.elim i (0 : Fin 1),hp 0]
      have hguard : S.run S.start (prefixList y (n+1)) =
          if v.2 0 then some (Sum.inr (v.1,gapBuffer y d (n+1))) else none := by
        rw [AdaptiveMultiheadGambler.prefixList_snoc',Selector.run_append,ih.2]
        change ((gapGuardStep R d ((R.run y n).1,gapBuffer y d n) (y n)).map Sum.inr) = _
        unfold gapGuardStep
        rw [gapObserve_eq,gapShift_eq y d n hdn]
        change (if v.2 0 then some (v.1,gapBuffer y d (n+1)) else none).map Sum.inr = _
        cases v.2 0 <;> simp
      have hmove : v.2 0 = true := by
        cases hv : v.2 0 with
        | false =>
          rcases hsafe with hpos | hnd
          · have h := hpos (n+1) (by dsimp [n]; omega)
            rw [hactual,hv,Bool.toNat_false] at h
            change n-d+0 = n+1-d at h
            omega
          · exact (hnd (n+1) (hguard.trans (by simp [hv]))).elim
        | true => rfl
      change (R.run y (n+1)).2 0=n+1-d ∧
        S.run S.start (prefixList y (n+1)) =
          some (Sum.inr ((R.run y (n+1)).1,gapBuffer y d (n+1)))
      rw [hactual,hguard,hmove]
      simp only [Bool.toNat_true,ite_true,and_true]
      omega
  constructor
  · intro n hn
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (hr e).1
  · funext n
    apply propext
    by_cases hn : n < M
    · change selectorPhysicalFlag S y n ↔ R.accepts (R.run y n).1 = true
      rw [selectionRun_congr_prefix R x y n (fun t ht => hpre t (ht.trans hn))]
      exact entranceGuard_flag_before x y _ _ _ _ n hn (fun t ht => hpre t (ht.trans hn))
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hn)
      change S.keep (S.run S.start (prefixList y (M+e))) = true ↔ _
      rw [(hr e).2]
      rfl

/-- The one-head cycle criterion supplies the constant-gap clause
of the two-head witness, keeping the full prescribed prefix. -/
theorem constantGapSelectionWitness_of_cycle (hcycle : SelectorCycleStatement)
    {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (x : ℕ → Fin 2) (hx : DimensionNormal 2 x)
    (hp : PositiveDensity (adaptiveFlag R x)) (hbad : ¬ BoundedDiscrepancy (adaptiveFlag R x))
    (N d n : ℕ) (hpos : ∀ t ≥ N, (R.run x t).2 0=t-d) :
    ∃ y, prefixList y n = prefixList x n ∧ AllHeadNormal y ∧
      PositiveDensity (adaptiveFlag R y) ∧ adim 2 {output y (adaptiveFlag R y)} < 1 ∧
      ∀ᶠ t : ℕ in atTop, t-(R.run x t).2 0 = d ∧ t-(R.run y t).2 0 = d := by
  let M := max n (max N d)
  let S := gapGuard R x M d
  have hM : N ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hd : d ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hm : (R.run x M).2 0=M-d := hpos M hM
  have hf : selectorPhysicalFlag S x = adaptiveFlag R x :=
    (gapGuard_simulates R x x M d hd (fun _ _ => rfl) hm
      (Or.inl (fun t ht => hpos t (hM.trans ht)))).2
  have hx' := selectorDimensionNormal_isNormal (by decide) (by decide : 0 < 2) x hx
  obtain ⟨y,hy,hyp,hyout⟩ := finiteSelector_witness_of_cycle S hcycle x hx'
    (by rwa [hf]) (by rwa [hf])
  have hnd : ∀ t, S.run S.start (prefixList y t) ≠ none :=
    entranceGuard_proper_live (M:=M) x y _ _ _ _ hyp
  have hpre : ∀ t<M, y t=x t :=
    entranceGuard_proper_prefix (M:=M) x y _ _ _ _ hyp
  obtain ⟨hmove,hflag⟩ := gapGuard_simulates R x y M d hd hpre hm (Or.inr hnd)
  refine ⟨y,?_,hy,by rwa [← hflag],?_,?_⟩
  · unfold prefixList
    exact congrArg List.ofFn (funext (fun i => hpre i.val (i.isLt.trans_le (le_max_left _ _))))
  · rw [← hflag]
    exact lt_of_le_of_ne (adim_le_one (by decide) (by decide) _) hyout
  · filter_upwards [eventually_ge_atTop M] with t ht
    rw [hpos t (hM.trans ht),hmove t ht]
    omega

end
end Agafonov.Algthermo.Heads
