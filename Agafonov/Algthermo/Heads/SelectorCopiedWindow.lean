module
public import Agafonov.Algthermo.Heads.SelectorCopyFootprint
public import Agafonov.Algthermo.Heads.SelectorUniformDuration
public import Agafonov.Algthermo.Heads.IndependentRootTests
@[expose] public section

/-!
# Conditional probability of a copied selection window

The lag transport in *Selection-based multi-head Kamae–Weiss*
(§3.9.3) reveals a vector of even roots between two even rank
cuts. The later window consumes that vector at the odd ranks
and distinct fresh roots at all other reads. The entrance state
and revealed vector are controlled by their joint mass.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Function MeasureTheory Multihead
open scoped BigOperators ENNReal Classical

noncomputable section

def prefixOf (u v : List (Fin 2)) : Prop := ∃ w, v = u++w

def copiedWindowEvenRoot (a : ℕ) {p : ℕ} (i : Fin p) : SelectorCopyRoots :=
  .inl (.inl (a+i.val))

def copiedWindowFreshRoot {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (a p m : ℕ) (u : List (Fin 2)) : Fin (p+m) → SelectorCopyRoots :=
  Fin.addCases (fun j => .inl (.inl (a+p+j.val)))
    (fun j => .inr (u.length-(S.select s u).length+j.val))

def copiedWindowSelected {p m : ℕ} (e : Fin p → Fin 2) (v : Fin (p+m) → Fin 2)
    (j : ℕ) : Fin 2 :=
  if hj : j/2 < p then
    if j%2 = 0 then v ((⟨j/2,hj⟩ : Fin p).castAdd m) else e ⟨j/2,hj⟩
  else 0

def copiedWindowDiscarded {p m : ℕ} (v : Fin (p+m) → Fin 2) (j : ℕ) : Fin 2 :=
  if hj : j < m then v ((⟨j,hj⟩ : Fin m).natAdd p) else 0

private def windowOddAddress {p : ℕ} (i : Fin p) : ℕ ⊕ ℕ := .inl (2*i.val+1)

private def windowFreshAddress (p m : ℕ) : Fin (p+m) → ℕ ⊕ ℕ :=
  Fin.addCases (fun i => .inl (2*i.val)) (fun j => .inr j.val)

private theorem windowOddAddress_injective (p : ℕ) : Function.Injective (windowOddAddress (p := p)) :=
  fun i j h => Fin.ext (by have := Sum.inl.inj h; omega)

private theorem windowFreshAddress_injective (p m : ℕ) : Function.Injective (windowFreshAddress p m) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro h
    simp only [windowFreshAddress,Fin.addCases_left] at h
    have he := Sum.inl.inj h
    exact congrArg (fun i : Fin p => i.castAdd m) (Fin.ext (by omega))
  · intro h
    simp only [windowFreshAddress,Fin.addCases_left,Fin.addCases_right] at h
    contradiction
  · intro h
    simp only [windowFreshAddress,Fin.addCases_left,Fin.addCases_right] at h
    contradiction
  · intro h
    simp only [windowFreshAddress,Fin.addCases_right] at h
    exact congrArg (fun i : Fin m => i.natAdd p) (Fin.ext (Sum.inr.inj h))

private theorem windowOdd_ne_fresh (p m : ℕ) (i : Fin p) (j : Fin (p+m)) :
    windowOddAddress i ≠ windowFreshAddress p m j := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro h
    simp only [windowOddAddress,windowFreshAddress,Fin.addCases_left] at h
    have H := Sum.inl.inj h
    omega
  · intro h
    simp only [windowOddAddress,windowFreshAddress,Fin.addCases_right] at h
    contradiction

private theorem windowSelected_eq (x : ℕ ⊕ ℕ → Fin 2) (p m i : ℕ) (hi : i < 2*p) :
    copiedWindowSelected (x ∘ windowOddAddress) (x ∘ windowFreshAddress p m) i = x (.inl i) := by
  have hp : i/2 < p := by omega
  by_cases h : i%2 = 0
  · simp only [copiedWindowSelected,dite_eq_left hp,ite_eq_left h,Function.comp_apply,
      windowFreshAddress,Fin.addCases_left]
    congr 2
    omega
  · simp only [copiedWindowSelected,dite_eq_left hp,ite_eq_right h,Function.comp_apply,windowOddAddress]
    congr 2
    omega

private theorem windowDiscarded_eq (x : ℕ ⊕ ℕ → Fin 2) (p m i : ℕ) (hi : i < m) :
    copiedWindowDiscarded (x ∘ windowFreshAddress p m) i = x (.inr i) := by
  simp only [copiedWindowDiscarded,dite_eq_left hi,Function.comp_apply,windowFreshAddress,Fin.addCases_right]

/-- Finite word test that the next window reaches its prescribed
retained rank at physical time m. -/
def selectorCopiedWindowTest {q : ℕ} (S : Selector (Fin 2) (Fin q)) (p m : ℕ)
    (s : Fin q) (e : Fin p → Fin 2) (v : Fin (p+m) → Fin 2) : Prop :=
  selectorCausalAtRank S s (copiedWindowSelected e v) (copiedWindowDiscarded v) (2*p) m

private theorem copiedWindowFreshRoot_injective {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (a p m : ℕ) (u : List (Fin 2)) :
    Function.Injective (copiedWindowFreshRoot S s a p m u) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro h
    simp only [copiedWindowFreshRoot,Fin.addCases_left] at h
    exact congrArg (fun i : Fin p => i.castAdd m) (Fin.ext (by have H := Sum.inl.inj (Sum.inl.inj h); omega))
  · intro h
    simp only [copiedWindowFreshRoot,Fin.addCases_left,Fin.addCases_right] at h
    contradiction
  · intro h
    simp only [copiedWindowFreshRoot,Fin.addCases_left,Fin.addCases_right] at h
    contradiction
  · intro h
    simp only [copiedWindowFreshRoot,Fin.addCases_right] at h
    exact congrArg (fun i : Fin m => i.natAdd p) (Fin.ext (Nat.add_left_cancel (Sum.inr.inj h)))

/-- At the later entrance the copied-window test for the actual
selected and discarded streams equals the finite test on its
revealed and fresh coordinates. -/
theorem selectorCopiedWindowTest_eq {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (a p m : ℕ) (u : List (Fin 2)) (z : SelectorCopyRoots → Fin 2)
    (hu : (S.select s u).length = 2*(a+p))
    (hcopy : ∀ i < p, rankCopyRoot g (2*(a+p+i)+1) = .inl (a+i)) :
    selectorCausalAtRank S (S.run s u)
      (fun i => z (.inl (rankCopyRoot g (2*(a+p)+i))))
      (fun i => z (.inr (u.length-2*(a+p)+i))) (2*p) m ↔
    selectorCopiedWindowTest S p m (S.run s u) (z ∘ copiedWindowEvenRoot a)
      (z ∘ copiedWindowFreshRoot S s a p m u) := by
  unfold selectorCopiedWindowTest
  apply selectorCausalAtRank_congr
  · intro i hi
    have hp : i/2 < p := by omega
    by_cases h : i%2 = 0
    · have he : rankCopyRoot g (2*(a+p)+i) = .inl (a+p+i/2) := by
        rw [rankCopyRoot,ite_eq_left (by omega : (2*(a+p)+i)%2 = 0)]
        congr 1
        omega
      simp only [he,copiedWindowSelected,dite_eq_left hp,ite_eq_left h,Function.comp_apply,
        copiedWindowFreshRoot,Fin.addCases_left]
    · have he : 2*(a+p)+i = 2*(a+p+i/2)+1 := by omega
      simp only [he,hcopy (i/2) hp,copiedWindowSelected,dite_eq_left hp,ite_eq_right h,Function.comp_apply,
        copiedWindowEvenRoot]
  · intro i hi
    have hm : i < m := by omega
    simp only [copiedWindowDiscarded,dite_eq_left hm,Function.comp_apply,copiedWindowFreshRoot,
      Fin.addCases_right,hu]

/-- Conditional lag transport at an earlier causal prefix. The
normalization is its cylinder mass times the sum of the independent
finite-window tests, averaged over the observed even-root vector. -/
theorem selectorCopiedWindow_event_le {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C) (s : Fin q) (hs : s ∈ C)
    (g : ℕ → ℕ) (a p m : ℕ) (v : List (Fin 2)) (hbase : (S.select s v).length = 2*a)
    (hcopy : ∀ i < p, rankCopyRoot g (2*(a+p+i)+1) = .inl (a+i)) :
    let read := selectorCopyRoot S s g
    fairRootLaw SelectorCopyRoots {z | ∃ u, selectorRankStop S s (2*(a+p)) u ∧ prefixOf v u ∧
      freshQueryWord read z u.length = u ∧
      selectorCausalAtRank S (S.run s u) (fun i => z (.inl (rankCopyRoot g (2*(a+p)+i))))
        (fun i => z (.inr (u.length-2*(a+p)+i))) (2*p) m} ≤
      fairRootLaw SelectorCopyRoots {z | freshQueryWord read z v.length = v} *
        ((2 : ℝ≥0∞)⁻¹)^p *
        (∑ e : C, ∑ u : Fin p → Fin 2, rootTestFraction (selectorCopiedWindowTest S p m e.val u)) := by
  intro read
  let U := {u : List (Fin 2) // selectorRankStop S s (2*(a+p)) u ∧ prefixOf v u}
  let stop (u : U) : Set (SelectorCopyRoots → Fin 2) := {z | freshQueryWord read z u.val.length = u.val}
  let base : Set (SelectorCopyRoots → Fin 2) := {z | freshQueryWord read z v.length = v}
  let B := selectorCopyQueries S s g v
  let Q (u : U) := selectorCopyQueries S s g u.val
  have hd : Pairwise (fun i j => Disjoint (stop i) (stop j)) := by
    intro u w h
    apply Set.disjoint_left.mpr
    intro z hu hw
    have hu' := (freshQueryTape_word read z u.val.length).trans hu
    have hw' := (freshQueryTape_word read z w.val.length).trans hw
    exact Set.disjoint_left.mp (selectorRankStop_cylinders_disjoint S s _ u.val w.val
      u.property.1 w.property.1 (fun he => h (Subtype.ext he))) hu' hw'
  have hle (u : U) : stop u ⊆ base := by
    intro z hz
    obtain ⟨l,hl⟩ := u.property.2
    have H := (freshQueryTape_word read z u.val.length).trans hz
    rw [hl,List.length_append,prefix_add] at H
    have he := (List.append_inj H (prefix_length _ _)).1
    exact (freshQueryTape_word read z v.length).symm.trans he
  have heven : Function.Injective (copiedWindowEvenRoot a (p := p)) := by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (Sum.inl.inj (Sum.inl.inj h)))
  have hfresh (u : U) (j : Fin (p+m)) : copiedWindowFreshRoot S s a p m u.val j ∉ Q u := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [copiedWindowFreshRoot,Fin.addCases_left]
      exact selectorCopyQueries_even_fresh S s g u.val (a+p) _ u.property.1.1 (Nat.le_add_right _ _)
    · rw [copiedWindowFreshRoot,Fin.addCases_right]
      exact selectorCopyQueries_discard_fresh S s g u.val _ (Nat.le_add_right _ _)
  have hfv (u : U) (j : Fin (p+m)) (i : Fin p) :
      copiedWindowFreshRoot S s a p m u.val j ≠ copiedWindowEvenRoot a i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro h
      simp only [copiedWindowFreshRoot,Fin.addCases_left,copiedWindowEvenRoot] at h
      have H := Sum.inl.inj (Sum.inl.inj h)
      have hi := i.isLt
      omega
    · intro h
      simp only [copiedWindowFreshRoot,Fin.addCases_right,copiedWindowEvenRoot] at h
      contradiction
  refine (measure_mono ?_).trans (stoppedReplay_event_le base B (selectorCopyCylinder_finite S s g v)
    stop Q (fun u => selectorCopyCylinder_finite S s g u.val) hle hd
    (fun u : U => (⟨S.run s u.val,selectorClass_run_mem S C hC s hs u.val⟩ : C))
    (copiedWindowEvenRoot a) heven (fun i => selectorCopyQueries_even_fresh S s g v a _ hbase
      (Nat.le_add_right _ _)) (fun u => copiedWindowFreshRoot S s a p m u.val)
    (fun _ => copiedWindowFreshRoot_injective S s a p m _) hfresh hfv
    (fun e : C => selectorCopiedWindowTest S p m e.val))
  rintro z ⟨u,hu,hvu,hmulti,ht⟩
  exact ⟨⟨u,hu,hvu⟩,hmulti,(selectorCopiedWindowTest_eq S s g a p m u z hu.1 hcopy).mp ht⟩

/-- When the observed vector is averaged independently, the
copied-window test has the ordinary fair physical input law. -/
theorem selectorCopiedWindow_uniform_average {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (p m : ℕ) :
    ((2 : ℝ≥0∞)⁻¹)^p*(∑ u : Fin p → Fin 2, rootTestFraction (selectorCopiedWindowTest S p m s u)) =
      fairRootLaw ℕ {z | selectorRankStop S s (2*p) (prefixList z m)} := by
  rw [← fairRoot_twoVectors_test windowOddAddress (windowFreshAddress p m)
    (windowOddAddress_injective p) (windowFreshAddress_injective p m) (windowOdd_ne_fresh p m)
    (selectorCopiedWindowTest S p m s)]
  have he : {z : ℕ ⊕ ℕ → Fin 2 |
      selectorCopiedWindowTest S p m s (z ∘ windowOddAddress) (z ∘ windowFreshAddress p m)} =
      {z | selectorCausalAtRank S s (z ∘ Sum.inl) (z ∘ Sum.inr) (2*p) m} := by
    ext z
    simp only [Set.mem_ofPred_eq,selectorCopiedWindowTest]
    apply selectorCausalAtRank_congr
    · exact windowSelected_eq z p m
    · exact fun i hi => windowDiscarded_eq z p m i (by omega)
  change fairRootLaw (ℕ ⊕ ℕ) {z | selectorCopiedWindowTest S p m s (z ∘ windowOddAddress) (z ∘ windowFreshAddress p m)} = _
  rw [he]
  exact selectorCausalAtRank_mass S s (2*p) m

/-- A target word of length at most twice the observed pair count
can be replayed from the observed odd letters and independent
fresh even and discarded letters. -/
def selectorCopiedWord {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    {p m : ℕ} (e : Fin p → Fin 2) (v : Fin (p+m) → Fin 2) : List (Fin 2) :=
  selectorCausalWord S s (copiedWindowSelected e v) (copiedWindowDiscarded v) m

/-- Averaging all three independent groups of letters gives the
ordinary fair-word probability for any test on the target. -/
theorem selectorCopiedWord_uniform_average {q : ℕ} (S : Selector (Fin 2) (Fin q))
    (s : Fin q) (p m : ℕ) (hm : m ≤ 2*p) (test : List (Fin 2) → Prop) :
    ((2 : ℝ≥0∞)⁻¹)^p*(∑ e : Fin p → Fin 2,
      rootTestFraction (fun v : Fin (p+m) → Fin 2 => test (selectorCopiedWord S s e v))) =
        rootTestFraction (fun w : Fin m → Fin 2 => test (List.ofFn w)) := by
  rw [← fairRoot_twoVectors_test windowOddAddress (windowFreshAddress p m)
    (windowOddAddress_injective p) (windowFreshAddress_injective p m) (windowOdd_ne_fresh p m)
    (fun e v => test (selectorCopiedWord S s e v))]
  have hword (x : ℕ ⊕ ℕ → Fin 2) :
      selectorCopiedWord S s (x ∘ windowOddAddress) (x ∘ windowFreshAddress p m) =
        selectorCausalWord S s (x ∘ Sum.inl) (x ∘ Sum.inr) m := by
    unfold selectorCopiedWord
    apply selectorCausalWord_congr_of_counts
    · intro i hi
      apply windowSelected_eq x p m
      have hlen := S.select_length_le s
        (selectorCausalWord S s (copiedWindowSelected (x ∘ windowOddAddress) (x ∘ windowFreshAddress p m))
          (copiedWindowDiscarded (x ∘ windowFreshAddress p m)) m)
      rw [selectorCausalWord_length] at hlen
      exact hi.trans_le (hlen.trans hm)
    · intro i hi
      exact windowDiscarded_eq x p m i (hi.trans_le (Nat.sub_le _ _))
  change fairRootLaw (ℕ ⊕ ℕ) {z | test (selectorCopiedWord S s (z ∘ windowOddAddress) (z ∘ windowFreshAddress p m))} = _
  simp_rw [hword]
  exact selectorCausalWord_event_mass S s Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr) m test

/-- The unread even and discarded coordinates of a target word,
with arbitrary and separate starting offsets. -/
def selectorTargetFreshRoot (b D p m : ℕ) : Fin (p+m) → SelectorCopyRoots :=
  Fin.addCases (fun i => .inl (.inl (b+i.val))) (fun j => .inr (D+j.val))

/-- The actual word read from a copied target equals the replay
from the observed even roots and the target's fresh addresses. -/
theorem selectorCopiedTargetWord_eq {q : ℕ} (S : Selector (Fin 2) (Fin q)) (s : Fin q)
    (g : ℕ → ℕ) (a b D p m : ℕ) (x : SelectorCopyRoots → Fin 2) (hm : m ≤ 2*p)
    (hcopy : ∀ i < p, rankCopyRoot g (2*(b+i)+1) = .inl (a+i)) :
    selectorCausalWord S s (fun i => x (.inl (rankCopyRoot g (2*b+i)))) (fun i => x (.inr (D+i))) m =
      selectorCopiedWord S s (x ∘ copiedWindowEvenRoot a) (x ∘ selectorTargetFreshRoot b D p m) := by
  unfold selectorCopiedWord
  apply selectorCausalWord_congr_of_counts
  · intro i hi
    have hlen := S.select_length_le s (selectorCausalWord S s
      (fun i => x (.inl (rankCopyRoot g (2*b+i)))) (fun i => x (.inr (D+i))) m)
    rw [selectorCausalWord_length] at hlen
    have hp : i/2 < p := by have := hi.trans_le (hlen.trans hm); omega
    by_cases h : i%2 = 0
    · have he : rankCopyRoot g (2*b+i) = .inl (b+i/2) := by
        rw [rankCopyRoot,ite_eq_left (by omega : (2*b+i)%2 = 0)]
        congr 1
        omega
      simp only [he,copiedWindowSelected,dite_eq_left hp,ite_eq_left h,Function.comp_apply,
        selectorTargetFreshRoot,Fin.addCases_left]
    · have he : 2*b+i = 2*(b+i/2)+1 := by omega
      simp only [he,hcopy (i/2) hp,copiedWindowSelected,dite_eq_left hp,ite_eq_right h,Function.comp_apply,
        copiedWindowEvenRoot]
  · intro i hi
    have hi' := hi.trans_le (Nat.sub_le _ _)
    simp only [copiedWindowDiscarded,dite_eq_left hi',Function.comp_apply,selectorTargetFreshRoot,Fin.addCases_right]

end
end Agafonov.Algthermo.Heads
