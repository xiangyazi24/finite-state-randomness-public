module
public import Agafonov.Algthermo.Heads.FairRootCylinders
public import Agafonov.Algthermo.Heads.FlaggedCopyTape
public import Agafonov.Algthermo.Heads.RankCopyRoots
@[expose] public section

/-!
# The finite conditional law of a flag-and-copy window

The good-block estimate of *Selection-based multi-head Kamae–Weiss*
(§3.7.2) keeps the preceding flags as part of the old view. A
prescribed new word fixes the new flags and hence the queried data
addresses. Copies whose earlier sources avoid the old windows and the
leader block leave a fair leader word after the old view is fixed.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal

noncomputable section

/-- A data cell uses an even-rank root, an exceptional odd-rank root,
or its own unselected filler root. -/
def flaggedPairRoot (g : ℕ → ℕ) (f : ℕ → Fin 2) (n : ℕ) : Sum (Sum ℕ ℕ) ℕ :=
  if f n = 1 then Sum.inl (rankCopyRoot g (retained (fun j => f j = 1) n))
  else Sum.inr n

/-- Flag roots are disjoint from all data roots. -/
abbrev FlagCopyRoots := Sum ℕ (Sum (Sum ℕ ℕ) ℕ)

/-- Extract the flag stream from a full realization of the roots. -/
def copyFlags (z : FlagCopyRoots → Fin 2) (n : ℕ) : Fin 2 := z (Sum.inl n)

/-- Extract the data symbols when each address is computed from its
own preceding and current flags. -/
def copyData (g : ℕ → ℕ) (z : FlagCopyRoots → Fin 2) (n : ℕ) : Fin 2 :=
  z (Sum.inr (flaggedPairRoot g (copyFlags z) n))

/-- The copy tape evaluated at its odd data coordinate agrees with that
coordinate's root read, regardless of the flag or copy status. -/
theorem flaggedCopyTape_data_root (g : ℕ → ℕ) (z : FlagCopyRoots → Fin 2) (n : ℕ) :
    flaggedCopyTape (copyFlags z)
      (rankCopyTape g (fun j => z (Sum.inr (Sum.inl (Sum.inl j))))
        (fun j => z (Sum.inr (Sum.inl (Sum.inr j)))))
      (fun j => z (Sum.inr (Sum.inr j))) (2*n+1) = copyData g z n := by
  rw [flaggedCopyTape, ite_eq_right (by omega : (2*n+1)%2 ≠ 0), show (2*n+1)/2 = n by omega]
  unfold copyData flaggedPairRoot
  by_cases h : copyFlags z n = 1
  · rw [ite_eq_left h, ite_eq_left h, rankCopyTape_at_root]
    cases rankCopyRoot g (retained (fun j => copyFlags z j = 1) n) <;> rfl
  · simp only [ite_eq_right h]

private theorem retained_flags_congr {f f' : ℕ → Fin 2} (n : ℕ)
    (h : ∀ j < n, f j = f' j) :
    retained (fun j => f j = 1) n = retained (fun j => f' j = 1) n := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    rw [retained_succ, retained_succ, ih (fun j hj => h j (by omega)), h n (by omega)]

private theorem flaggedPairRoot_congr (g : ℕ → ℕ) (f f' : ℕ → Fin 2) (n : ℕ)
    (h : ∀ t ≤ n, f t = f' t) : flaggedPairRoot g f n = flaggedPairRoot g f' n := by
  unfold flaggedPairRoot
  rw [h n le_rfl, retained_flags_congr n (fun t ht => h t ht.le)]

private theorem flaggedDataRoot_collision (g : ℕ → ℕ) (f : ℕ → Fin 2) (u v : ℕ) (huv : u < v)
    (h : flaggedPairRoot g f u = flaggedPairRoot g f v) :
    f u = 1 ∧ f v = 1 ∧
      let r := retained (fun j => f j = 1) v
      r%2=1 ∧ rankCopyCount g (r/2+1) ≠ rankCopyCount g (r/2) ∧
        retained (fun j => f j = 1) u = 2*rankCopyCount g (r/2) := by
  by_cases hu : f u = 1 <;> by_cases hv : f v = 1
  · simp only [flaggedPairRoot, ite_eq_left hu, ite_eq_left hv, Sum.inl.injEq] at h
    have hlt : retained (fun j => f j = 1) u < retained (fun j => f j = 1) v := by
      have hi := (retainedIntervalBound (fun j => f j = 1) (u+1) (v-(u+1))).1
      rw [Nat.add_sub_of_le (by omega : u+1 ≤ v), retained_succ, ite_eq_left hu] at hi
      omega
    exact ⟨hu,hv,rankCopyRoot_collision g _ _ hlt h⟩
  · simp [flaggedPairRoot,hu,hv] at h
  · simp [flaggedPairRoot,hu,hv] at h
  · simp only [flaggedPairRoot, ite_eq_right hu, ite_eq_right hv, Sum.inr.injEq] at h
    omega

/-- Once the selected source addresses of the leader avoid all queried
data pairs, the corresponding roots are fresh and mutually distinct. -/
theorem flaggedPairRoot_separation (g : ℕ → ℕ) (f : ℕ → Fin 2) (old leader : Set ℕ)
    (hold : ∀ u ∈ old, ∀ v ∈ leader, u < v)
    (hsource : ∀ v ∈ leader, f v = 1 →
      let r := retained (fun j => f j = 1) v
      r%2=1 → rankCopyCount g (r/2+1) ≠ rankCopyCount g (r/2) →
      ∀ u ∈ old ∪ leader, f u = 1 → retained (fun j => f j = 1) u ≠ 2*rankCopyCount g (r/2)) :
    Set.InjOn (flaggedPairRoot g f) leader ∧
      ∀ u ∈ old, ∀ v ∈ leader, flaggedPairRoot g f u ≠ flaggedPairRoot g f v := by
  have hne (u v : ℕ) (hu : u ∈ old ∪ leader) (hv : v ∈ leader) (hlt : u < v) :
      flaggedPairRoot g f u ≠ flaggedPairRoot g f v := by
    intro h
    obtain ⟨hu',hv',hr,hc,he⟩ := flaggedDataRoot_collision g f u v hlt h
    exact hsource v hv hv' hr hc u hu hu' he
  refine ⟨?_, fun u hu v hv => hne u v (Or.inl hu) hv (hold u hu v hv)⟩
  intro u hu v hv he
  rcases lt_trichotomy u v with h | h | h
  · exact (hne u v (Or.inr hu) hv h he).elim
  · exact h
  · exact (hne v u (Or.inr hv) hu h he.symm).elim

/-- Fixing the preceding flags and old data leaves every leader word
with its fair mass, provided the queried source addresses for that
word give distinct and fresh roots. The new flags of the word enter
the joint event, so they are not treated as extra conditioning. -/
theorem flaggedPairWindow_mass (g : ℕ → ℕ) (N L : ℕ) (O : Finset ℕ)
    (hO : ∀ j ∈ O, j < N)
    (f : ℕ → Fin 2) (old : O → Fin 2) (val : Fin L → Fin 2)
    (hnew : Function.Injective (fun i : Fin L => flaggedPairRoot g f (N+i.val)))
    (hdisj : ∀ i : O, ∀ j : Fin L, flaggedPairRoot g f i.val ≠ flaggedPairRoot g f (N+j.val)) :
    fairRootLaw FlagCopyRoots
        {z | (∀ t < N+L, copyFlags z t = f t) ∧
          (∀ i : O, copyData g z i.val = old i) ∧ (∀ j : Fin L, copyData g z (N+j.val) = val j)} =
      fairRootLaw FlagCopyRoots
        {z | (∀ t < N, copyFlags z t = f t) ∧ (∀ i : O, copyData g z i.val = old i)} *
          ((2 : ℝ≥0∞)⁻¹)^(2*L) := by
  let a : Fin N ⊕ O → FlagCopyRoots := Sum.elim (fun i => Sum.inl i.val)
    (fun i => Sum.inr (flaggedPairRoot g f i.val))
  let b : Fin L ⊕ Fin L → FlagCopyRoots := Sum.elim (fun i => Sum.inl (N+i.val))
    (fun i => Sum.inr (flaggedPairRoot g f (N+i.val)))
  let va : Fin N ⊕ O → Fin 2 := Sum.elim (fun i => f i.val) old
  let vb : Fin L ⊕ Fin L → Fin 2 := Sum.elim (fun i => f (N+i.val)) val
  have hb : Function.Injective b := by
    intro u v he
    cases u <;> cases v
    all_goals simp only [b, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq] at he ⊢
    · exact Fin.ext (by omega)
    · cases he
    · cases he
    · exact hnew he
  have hab (i : Fin N ⊕ O) (j : Fin L ⊕ Fin L) : a i ≠ b j := by
    intro h
    cases i <;> cases j
    all_goals simp only [a,b,Sum.elim_inl,Sum.elim_inr,Sum.inl.injEq,Sum.inr.injEq] at h
    · omega
    · cases h
    · cases h
    · exact hdisj _ _ h
  have holdroot (z : FlagCopyRoots → Fin 2) :
      (∀ i, z (a i) = va i) ↔
        (∀ t < N, copyFlags z t = f t) ∧ (∀ i : O, copyData g z i.val = old i) := by
    constructor
    · intro hz
      have hf t (ht : t < N) : copyFlags z t = f t := hz (Sum.inl ⟨t,ht⟩)
      refine ⟨hf, fun i => ?_⟩
      unfold copyData
      rw [flaggedPairRoot_congr g (copyFlags z) f _ (fun t ht => hf t (lt_of_le_of_lt ht (hO _ i.property)))]
      exact hz (Sum.inr i)
    · rintro ⟨hf,ho⟩ (i | i)
      · exact hf _ i.isLt
      · have hi := ho i
        unfold copyData at hi
        rw [flaggedPairRoot_congr g (copyFlags z) f _ (fun t ht => hf t (lt_of_le_of_lt ht (hO _ i.property)))] at hi
        exact hi
  have hrootBoth (z : FlagCopyRoots → Fin 2) :
      ((∀ i, z (a i) = va i) ∧ (∀ j, z (b j) = vb j)) ↔
        (∀ t < N+L, copyFlags z t = f t) ∧
          (∀ i : O, copyData g z i.val = old i) ∧ (∀ j : Fin L, copyData g z (N+j.val) = val j) := by
    constructor
    · rintro ⟨ha,hb⟩
      have ⟨hfold,hold⟩ := (holdroot z).mp ha
      have hf t (ht : t < N+L) : copyFlags z t = f t := by
        by_cases hn : t < N
        · exact hfold t hn
        · let j : Fin L := ⟨t-N, by omega⟩
          have hnj : N+j.val = t := by dsimp [j]; omega
          simpa only [copyFlags,b,vb,Sum.elim_inl,hnj] using hb (Sum.inl j)
      refine ⟨hf,hold,fun j => ?_⟩
      unfold copyData
      rw [flaggedPairRoot_congr g (copyFlags z) f _ (fun t ht => hf t (by have := j.isLt; omega))]
      exact hb (Sum.inr j)
    · rintro ⟨hf,hold,hval⟩
      refine ⟨(holdroot z).mpr ⟨fun t ht => hf t (by omega),hold⟩,?_⟩
      rintro (j | j)
      · exact hf _ (by have := j.isLt; omega)
      · have hj := hval j
        unfold copyData at hj
        rw [flaggedPairRoot_congr g (copyFlags z) f _ (fun t ht => hf t (by have := j.isLt; omega))] at hj
        exact hj
  have holdcyl : {z : FlagCopyRoots → Fin 2 | ∀ i, z (a i) = va i} =
      {z | (∀ t < N, copyFlags z t = f t) ∧ (∀ i : O, copyData g z i.val = old i)} := Set.ext holdroot
  have heBoth : {z : FlagCopyRoots → Fin 2 | (∀ i, z (a i) = va i) ∧ (∀ j, z (b j) = vb j)} =
      {z | (∀ t < N+L, copyFlags z t = f t) ∧
        (∀ i : O, copyData g z i.val = old i) ∧ (∀ j : Fin L, copyData g z (N+j.val) = val j)} :=
    Set.ext hrootBoth
  rw [← heBoth,← holdcyl]
  simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using fairRoot_query_mass a b va vb hb hab

end
end Agafonov.Algthermo.Heads
