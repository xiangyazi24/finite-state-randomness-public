module
public import Agafonov.Algthermo.Heads.SelectorCopiedWindow
public import Agafonov.Algthermo.Heads.SelectorCopyZones
@[expose] public section

/-!
# Fresh root vectors at the two guessed selector boundaries

The noncontact replay of *Selection-based multi-head Kamae–Weiss*
(§3.9.2) uses disjoint middle and target vectors. Their scopes are
fixed by the two guessed discarded counts and the selected rank
cutoffs. Both vectors avoid the source-exit cylinder.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- The first part of the replay vector supplies the middle's even
letters and the discarded ranks between exit and target. The
second part supplies the target's fresh letters. -/
def selectorExitFreshRoot (R lag L D E m : ℕ) :
    Fin (((lag-L)+(E-D))+(L+m)) → SelectorCopyRoots :=
  Fin.addCases (selectorTargetFreshRoot (R-lag+L) D (lag-L) (E-D))
    (selectorTargetFreshRoot R E L m)

/-- The even and discarded addresses used in one component of
the fresh vector are injective. -/
theorem selectorTargetFreshRoot_injective (a b p m : ℕ) :
    Function.Injective (selectorTargetFreshRoot a b p m) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [selectorTargetFreshRoot,Fin.addCases_left,Fin.addCases_right,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]
  · intro h
    exact congrArg (fun t : Fin p => t.castAdd m) (Fin.ext (Nat.add_left_cancel h))
  · exact False.elim
  · exact False.elim
  · intro h
    exact congrArg (fun t : Fin m => t.natAdd p) (Fin.ext (Nat.add_left_cancel h))

private theorem targetFresh_disjoint (a b p m c d r n : ℕ) (h₁ : a+p ≤ c) (h₂ : b+m ≤ d)
    (i : Fin (p+m)) (j : Fin (r+n)) :
    selectorTargetFreshRoot a b p m i ≠ selectorTargetFreshRoot c d r n j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [selectorTargetFreshRoot]
  · have hi := i.isLt
    omega
  · have hi := i.isLt
    omega

/-- Every position of the combined fresh vector has a distinct
address. -/
theorem selectorExitFreshRoot_injective (R lag L D E m : ℕ)
    (hlag : L ≤ lag) (hR : lag ≤ R) (hD : D ≤ E) :
    Function.Injective (selectorExitFreshRoot R lag L D E m) := by
  let h := (lag-L)+(E-D)
  let v := L+m
  let A := selectorTargetFreshRoot (R-lag+L) D (lag-L) (E-D)
  let B := selectorTargetFreshRoot R E L m
  have hsep (i : Fin h) (j : Fin v) : A i ≠ B j :=
    targetFresh_disjoint _ _ _ _ _ _ _ _ (by omega) (by omega) i j
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [selectorExitFreshRoot,Fin.addCases_left,Fin.addCases_right]
  · exact fun he => congrArg (fun t : Fin h => t.castAdd v) (selectorTargetFreshRoot_injective _ _ _ _ he)
  · exact fun he => (hsep i j he).elim
  · exact fun he => (hsep j i he.symm).elim
  · exact fun he => congrArg (fun t : Fin v => t.natAdd h) (selectorTargetFreshRoot_injective _ _ _ _ he)

private theorem targetFresh_unread {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (w : List (Fin 2)) (a b p m e : ℕ) (hk : (S.select s w).length = 2*e)
    (ha : e ≤ a) (hb : w.length-(S.select s w).length ≤ b) (i : Fin (p+m)) :
    selectorTargetFreshRoot a b p m i ∉ selectorCopyQueries S s g w := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [selectorTargetFreshRoot,Fin.addCases_left]
    exact selectorCopyQueries_even_fresh S s g w _ _ hk (ha.trans (Nat.le_add_right _ _))
  · rw [selectorTargetFreshRoot,Fin.addCases_right]
    exact selectorCopyQueries_discard_fresh S s g w _ (hb.trans (Nat.le_add_right _ _))

/-- None of the combined fresh addresses occurs in a source-exit
word with the prescribed selected and discarded counts. -/
theorem selectorExitFreshRoot_unread {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (w : List (Fin 2)) (R lag L D E m : ℕ)
    (hlag : L ≤ lag) (hR : lag ≤ R) (hD : D ≤ E)
    (hk : (S.select s w).length = 2*(R-lag+L))
    (hd : w.length-(S.select s w).length = D)
    (i : Fin (((lag-L)+(E-D))+(L+m))) :
    selectorExitFreshRoot R lag L D E m i ∉ selectorCopyQueries S s g w := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [selectorExitFreshRoot,Fin.addCases_left]
    exact targetFresh_unread S s g w _ _ _ _ _ hk le_rfl hd.le i
  · rw [selectorExitFreshRoot,Fin.addCases_right]
    exact targetFresh_unread S s g w _ _ _ _ _ hk (by omega) (hd.trans_le hD) i

private theorem targetFresh_ne_source (R lag L a b p m : ℕ)
    (ha : R-lag+L ≤ a) (i : Fin (p+m)) (j : Fin L) :
    selectorTargetFreshRoot a b p m i ≠ selectorZoneSourceRoot R lag L j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [selectorTargetFreshRoot,selectorZoneSourceRoot]
    have hj := j.isLt
    omega
  · simp [selectorTargetFreshRoot,selectorZoneSourceRoot]

/-- The middle and target fresh vectors omit all observed source
coordinates, even though the target will later use their values. -/
theorem selectorExitFreshRoot_ne_source (R lag L D E m : ℕ) (hlag : L ≤ lag) (hR : lag ≤ R)
    (i : Fin (((lag-L)+(E-D))+(L+m))) (j : Fin L) :
    selectorExitFreshRoot R lag L D E m i ≠ selectorZoneSourceRoot R lag L j := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [selectorExitFreshRoot,Fin.addCases_left]
    exact targetFresh_ne_source R lag L _ _ _ _ le_rfl i j
  · rw [selectorExitFreshRoot,Fin.addCases_right]
    exact targetFresh_ne_source R lag L _ _ _ _ (by omega) i j

end Agafonov.Algthermo.Heads
