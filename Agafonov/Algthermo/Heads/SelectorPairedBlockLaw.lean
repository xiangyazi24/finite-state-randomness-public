module
public import Agafonov.Algthermo.Heads.SelectorClockFootprint
public import Agafonov.Algthermo.Heads.FairRootEncodedFiber
@[expose] public section

/-!
# Averaging the overflow coordinates of the physical paired clock

The paired clock estimate in *Selection-based multi-head
Kamae–Weiss* (§3.14.10) uses independent finite-alphabet marker
bits for each block. Arbitrary outside input tables and a final
incomplete block can be averaged after the rejoining atom bound.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped ENNReal Classical BigOperators

noncomputable section

def indexedPathWeight {Q W : Type*} (step : ℕ → Q → W → Q) (wt : ℕ → Q → W → ℤ)
    (terminal : ℕ → Q → ℤ) (x : ℕ → W) : ℕ → Q → ℕ → ℤ
  | i,s,0 => terminal i s
  | i,s,n+1 => wt i s (x i)+indexedPathWeight step wt terminal x (i+1) (step i s (x i)) n

private theorem indexedPathWeight_word {Q W : Type*} (step : ℕ → Q → W → Q)
    (wt : ℕ → Q → W → ℤ) (terminal : ℕ → Q → ℤ) (x : ℕ → W)
    (i : ℕ) (s : Q) (n : ℕ) :
    indexedPathWeight step wt terminal x i s n =
      rejoiningPathWeight (fun p : ℕ × Q => fun a => (p.1+1,step p.1 p.2 a))
        (fun p => wt p.1 p.2) (fun p => terminal p.1 p.2) (i,s)
        (List.ofFn (fun j : Fin n => x (i+j.val))) := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
      simp only [indexedPathWeight,List.ofFn_succ,Fin.val_zero,Nat.add_zero,rejoiningPathWeight]
      rw [ih]
      congr 2
      apply congrArg List.ofFn
      funext j
      exact congrArg x (by simp only [Fin.val_succ]; omega)

private theorem indexedPathWeight_compare {Q W V : Type*} (step : ℕ → Q → W → Q)
    (wt : ℕ → Q → W → ℤ) (terminal : ℕ → Q → ℤ) (x : ℕ → W)
    (step' : ℕ → Q → V → Q) (wt' : ℕ → Q → V → ℤ) (terminal' : ℕ → Q → ℤ) (y : ℕ → V)
    (i : ℕ) (s : Q) (n : ℕ)
    (hstep : ∀ j, i ≤ j → j < i+n → ∀ t, step j t (x j) = step' j t (y j))
    (hweight : ∀ j, i ≤ j → j < i+n → ∀ t, wt j t (x j) = wt' j t (y j))
    (hterm : ∀ t, terminal (i+n) t = terminal' (i+n) t) :
    indexedPathWeight step wt terminal x i s n = indexedPathWeight step' wt' terminal' y i s n := by
  induction n generalizing i s with
  | zero => simpa only [indexedPathWeight,Nat.add_zero] using hterm s
  | succ n ih =>
      simp only [indexedPathWeight,hweight i le_rfl (by omega) s,hstep i le_rfl (by omega) s]
      rw [ih (i+1) _ (fun j hj hj' t => hstep j (by omega) (by omega) t)
        (fun j hj hj' t => hweight j (by omega) (by omega) t)]
      intro t
      simpa only [show i+1+n = i+(n+1) by omega] using hterm t

private theorem indexedPathWeight_shift {Q W : Type*} (step : ℕ → Q → W → Q)
    (wt : ℕ → Q → W → ℤ) (terminal : ℕ → Q → ℤ) (x : ℕ → W)
    (k i : ℕ) (s : Q) (n : ℕ) :
    indexedPathWeight step wt terminal x (k+i) s n =
      indexedPathWeight (fun j => step (k+j)) (fun j => wt (k+j))
        (fun j => terminal (k+j)) (fun j => x (k+j)) i s n := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih =>
      simp only [indexedPathWeight]
      rw [show k+i+1 = k+(i+1) by omega,ih]

/-- The independently refreshed paired block arrays give a relative
physical clock displacement including its final partial macro block. -/
def selectorPairedMacroWeight {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (s : SelectorClockPair R D) (B H N remainder : ℕ) (x : ℕ × SelectorPairedRoots → Fin 2) : ℤ :=
  indexedPathWeight (fun _ p w => (selectorPairedBlock R D hD p B H w).1)
    (fun _ p w => (selectorPairedBlock R D hD p B H w).2)
    (fun i p => (selectorPairedBlock R D hD p remainder H (fun r => x (i,r))).2)
    (fun i r => x (i,r)) 0 s N

/-- The terminal residual block is the zero-full-block clock. -/
theorem selectorPairedMacroWeight_zero {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (s : SelectorClockPair R D) (B H r : ℕ) (x : ℕ × SelectorPairedRoots → Fin 2) :
    selectorPairedMacroWeight R D hD s B H 0 r x =
      (selectorPairedBlock R D hD s r H (fun a => x (0,a))).2 := rfl

/-- A full block adds its physical displacement and restarts with
the remaining arrays. -/
theorem selectorPairedMacroWeight_succ {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (s : SelectorClockPair R D) (B H N r : ℕ) (x : ℕ × SelectorPairedRoots → Fin 2) :
    let a := selectorPairedBlock R D hD s B H (fun j => x (0,j))
    selectorPairedMacroWeight R D hD s B H (N+1) r x = a.2+
      selectorPairedMacroWeight R D hD a.1 B H N r (fun j => x (j.1+1,j.2)) := by
  intro a
  unfold selectorPairedMacroWeight
  simp only [indexedPathWeight]
  rw [show 0+1 = 1+0 by omega,indexedPathWeight_shift]
  simp only [Nat.add_comm 1]
  rfl

private theorem selectorPairedMacroWeight_event {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (B cap : ℕ) (Q : Finset SelectorPairedRoots)
    (N remainder : ℕ) (s : SelectorClockPair R D) (y : ℤ) :
    let U := selectorPairedBlockFootprint R D cap ∪ Q
    let O := ((Finset.range (N+1)).product U).filter (fun p => ¬ (p.1 < N ∧ p.2 ∈ Q))
    let addr (p : Fin N × Q) : ℕ × SelectorPairedRoots := (p.1.val,p.2.val)
    let outside (v : O → Fin 2) (i : ℕ) (r : SelectorPairedRoots) :=
      if h : (i,r) ∈ O then v ⟨(i,r),h⟩ else 0
    let step (v : O → Fin 2) (i : ℕ) (p : SelectorClockPair R D) (w : Q → Fin 2) :=
      (selectorPairedBlock R D hD p B cap (selectorMarkerPatch Q w (outside v i))).1
    let wt (v : O → Fin 2) (i : ℕ) (p : SelectorClockPair R D) (w : Q → Fin 2) :=
      (selectorPairedBlock R D hD p B cap (selectorMarkerPatch Q w (outside v i))).2
    let terminal (v : O → Fin 2) (i : ℕ) (p : SelectorClockPair R D) :=
      (selectorPairedBlock R D hD p remainder cap (outside v i)).2
    let pred (v : O → Fin 2) (w : Fin N → Q → Fin 2) :=
      rejoiningPathWeight (fun p : ℕ × SelectorClockPair R D => fun a =>
        (p.1+1,step v p.1 p.2 a)) (fun p => wt v p.1 p.2) (fun p => terminal v p.1 p.2)
        (0,s) (List.ofFn w) = y
    {x | selectorPairedMacroWeight R D hD s B cap N remainder x = y} ⊆
      {x | pred (fun i : O => x i.val) (fun i j => x (addr (i,j)))} := by
  intro U O addr outside step wt terminal pred x hx
  let v (j : O) := x j.val
  let w (j : Fin N × Q) := x (addr j)
  let words (i : ℕ) (j : Q) := if h : i < N then w (⟨i,h⟩,j) else 0
  have hblock (i : ℕ) (hi : i < N) (p : SelectorClockPair R D) :
      selectorPairedBlock R D hD p B cap (fun r => x (i,r)) =
      selectorPairedBlock R D hD p B cap (selectorMarkerPatch Q (words i) (outside v i)) := by
    apply selectorPairedBlock_congr_footprint
    intro r hr
    by_cases hQ : r ∈ Q
    · simp only [selectorMarkerPatch,dite_eq_left hQ,words,dite_eq_left hi,w,addr]
    · have ho : (i,r) ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega),Finset.mem_union_left _ hr⟩,fun h => hQ h.2⟩
      simp only [selectorMarkerPatch,dite_eq_right hQ,outside,dite_eq_left ho,v]
  have hterminal (p : SelectorClockPair R D) :
      selectorPairedBlock R D hD p remainder cap (fun r => x (N,r)) =
      selectorPairedBlock R D hD p remainder cap (outside v N) := by
    apply selectorPairedBlock_congr_footprint
    intro r hr
    have ho : (N,r) ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),Finset.mem_union_left _ hr⟩,fun h => (Nat.lt_irrefl _) h.1⟩
    simp only [outside,dite_eq_left ho,v]
  change selectorPairedMacroWeight R D hD s B cap N remainder x = y at hx
  unfold selectorPairedMacroWeight at hx
  have he := indexedPathWeight_compare
    (fun _ p a => (selectorPairedBlock R D hD p B cap a).1)
    (fun _ p a => (selectorPairedBlock R D hD p B cap a).2)
    (fun i p => (selectorPairedBlock R D hD p remainder cap (fun r => x (i,r))).2)
    (fun i r => x (i,r)) (step v) (wt v) (terminal v) words 0 s N
    (fun j _ hj p => congrArg Prod.fst (hblock j (by omega) p))
    (fun j _ hj p => congrArg Prod.snd (hblock j (by omega) p))
    (fun p => by simpa only [Nat.zero_add] using congrArg Prod.snd (hterminal p))
  rw [he,indexedPathWeight_word] at hx
  have hw : (fun i : Fin N => words (0+i.val)) = fun i : Fin N => fun j : Q => w (i,j) := by
    funext i j
    simp only [Nat.zero_add,words,dite_eq_left i.isLt]
  rw [hw] at hx
  exact hx

private theorem selectorPairedMacroWeight_bound {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (B cap : ℕ) (Q : Finset SelectorPairedRoots) (A : ℝ)
    (hprob : ∀ (outside : ℕ → SelectorPairedRoots → Fin 2) (terminal : ℕ → SelectorClockPair R D → ℤ)
      (s : SelectorClockPair R D) (N : ℕ) (y : ℤ),
      let move (p : ℕ × SelectorClockPair R D) (w : Q → Fin 2) :=
        (p.1+1,(selectorPairedBlock R D hD p.2 B cap (selectorMarkerPatch Q w (outside p.1))).1)
      let wt (p : ℕ × SelectorClockPair R D) (w : Q → Fin 2) :=
        (selectorPairedBlock R D hD p.2 B cap (selectorMarkerPatch Q w (outside p.1))).2
      finiteUniformLaw (Fin N → Q → Fin 2) {w | rejoiningPathWeight move wt
        (fun p => terminal p.1 p.2) (0,s) (List.ofFn w) = y} ≤ ENNReal.ofReal (A/Real.sqrt ((N : ℝ)+1)))
    (N remainder : ℕ) (s : SelectorClockPair R D) (y : ℤ) :
    fairRootLaw (ℕ × SelectorPairedRoots) {x | selectorPairedMacroWeight R D hD s B cap N remainder x = y} ≤
      ENNReal.ofReal (A/Real.sqrt ((N : ℝ)+1)) := by
  let U := selectorPairedBlockFootprint R D cap ∪ Q
  let O := ((Finset.range (N+1)).product U).filter (fun p => ¬ (p.1 < N ∧ p.2 ∈ Q))
  let addr (p : Fin N × Q) : ℕ × SelectorPairedRoots := (p.1.val,p.2.val)
  have hinj : Function.Injective addr := by
    intro p q h
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hnew (p : Fin N × Q) : addr p ∉ O := by
    intro h
    exact (Finset.mem_filter.mp h).2 ⟨p.1.isLt,p.2.property⟩
  let outside (v : O → Fin 2) (i : ℕ) (r : SelectorPairedRoots) :=
    if h : (i,r) ∈ O then v ⟨(i,r),h⟩ else 0
  let step (v : O → Fin 2) (i : ℕ) (p : SelectorClockPair R D) (w : Q → Fin 2) :=
    (selectorPairedBlock R D hD p B cap (selectorMarkerPatch Q w (outside v i))).1
  let wt (v : O → Fin 2) (i : ℕ) (p : SelectorClockPair R D) (w : Q → Fin 2) :=
    (selectorPairedBlock R D hD p B cap (selectorMarkerPatch Q w (outside v i))).2
  let terminal (v : O → Fin 2) (i : ℕ) (p : SelectorClockPair R D) :=
    (selectorPairedBlock R D hD p remainder cap (outside v i)).2
  let pred (v : O → Fin 2) (w : Fin N → Q → Fin 2) :=
    rejoiningPathWeight (fun p : ℕ × SelectorClockPair R D => fun a =>
      (p.1+1,step v p.1 p.2 a)) (fun p => wt v p.1 p.2) (fun p => terminal v p.1 p.2)
      (0,s) (List.ofFn w) = y
  have hrow (v : O → Fin 2) : finiteUniformLaw (Fin N → Q → Fin 2) {w | pred v w} ≤
      ENNReal.ofReal (A/Real.sqrt ((N : ℝ)+1)) :=
    hprob (outside v) (terminal v) s N y
  let curry : (Fin N × Q → Fin 2) ≃ (Fin N → Q → Fin 2) :=
    ⟨fun w i j => w (i,j),fun w p => w p.1 p.2,fun w => funext fun _ => rfl,fun w => rfl⟩
  have htest : fairRootLaw (ℕ × SelectorPairedRoots)
      {x | pred (fun i : O => x i.val) (curry (fun j => x (addr j)))} ≤ ENNReal.ofReal (A/Real.sqrt ((N : ℝ)+1)) :=
    fairRoot_encodedFiber_le (I := ℕ × SelectorPairedRoots) (J := Fin N × Q)
      (A := Fin N → Q → Fin 2) O addr hinj hnew curry pred _ hrow
  have hsub : {x | selectorPairedMacroWeight R D hD s B cap N remainder x = y} ⊆
      {x | pred (fun i : O => x i.val) (fun i j => x (addr (i,j)))} :=
    selectorPairedMacroWeight_event R D hD B cap Q N remainder s y
  change fairRootLaw (ℕ × SelectorPairedRoots)
    {x | pred (fun i : O => x i.val) (fun i j => x (addr (i,j)))} ≤ _ at htest
  exact (measure_mono hsub).trans htest

/-- The capped block clock has the inverse square-root atom bound
under the full independent raw array law, including finite overflow
coordinates and the independently restarted terminal partial block. -/
theorem selectorPairedMacroWeight_atom {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (C : Finset (Fin q × Fin 2)) (hC : ClosedLetterClass (freeSelectorStep R) C)
    (D : Finset ((Fin q × Fin 2) × Bool)) (hD : ClosedLetterClass (selectorParityLift (selectorFreeControl R)).step D)
    (hproj : D.image Prod.fst = C) (hret : ∀ p : Bool, ∃ t ∈ D, R.accepts t.1.1 = true ∧ t.2 = p)
    (z : Fin q × Fin 2) (hz : z ∈ C) (hk : R.accepts z.1 = true) (u v : List (Fin 2 × Fin 2))
    (hu : u.foldl (freeSelectorStep R) z = z) (hv : v.foldl (freeSelectorStep R) z = z)
    (hneq : selectorFreeCount R z u*v.length ≠ selectorFreeCount R z v*u.length) :
    ∃ B : ℕ, 0 < B ∧ ∃ H₀ : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ H ≥ H₀, ∀ N remainder, ∀ s : SelectorClockPair R D, ∀ y : ℤ,
      fairRootLaw (ℕ × SelectorPairedRoots)
        {x | selectorPairedMacroWeight R D hD s B H N remainder x = y} ≤
        ENNReal.ofReal (A/Real.sqrt ((N : ℝ)+1)) := by
  obtain ⟨B,hB,H₀,Q,A,hA,H⟩ := selectorPairedBlock_atom R C hC D hD hproj hret z hz hk u v hu hv hneq
  refine ⟨B,hB,H₀,A,hA,?_⟩
  intro cap hcap N remainder s y
  exact selectorPairedMacroWeight_bound R D hD B cap Q A (H cap hcap) N remainder s y

end
end Agafonov.Algthermo.Heads
