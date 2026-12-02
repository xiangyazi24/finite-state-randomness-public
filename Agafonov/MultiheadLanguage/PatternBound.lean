import Agafonov.MultiheadLanguage.Pattern
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Structural bounds for untimed patterns

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
Theorem 1, Section 2 (P5 and P6). A pattern preserves the order of
the kept configurations, not their time indices (audit D6, E12).
For a monotone layout, each change of type strictly increases the
sum of head types. The sum is bounded by k times the largest type.
-/

namespace Agafonov.MultiheadLanguage

open scoped BigOperators

variable {α : Type} {k q : ℕ}

/-- Adjacent monotonicity of a natural-valued list statistic implies
monotonicity between all ordered indices. -/
private theorem pb_index_mono {β : Type} (l : List β) (f : β → ℕ)
    (hs : ∀ (i : ℕ) (hi : i + 1 < l.length), f l[i] ≤ f l[i + 1])
    (i j : ℕ) (hij : i ≤ j) (hj : j < l.length) :
    f (l[i]'(lt_of_le_of_lt hij hj)) ≤ f l[j] := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases he : i = j + 1
    · subst i
      exact le_rfl
    · have hij' : i ≤ j := by omega
      have hj' : j < l.length := by omega
      exact (ih hij' hj').trans (hs j hj)

/-- One step moves each head by either zero or one cell. -/
private theorem pb_step_pos_le (sense : Bool) (A : Machine α k q) (w : List α)
    (c d : Config k q) (hs : Step sense A w c d) (h : Fin k) :
    c.pos h ≤ d.pos h := by
  obtain ⟨_, a, _, _, hm, _⟩ := hs
  rw [hm h]
  omega

/-- Positions never decrease along a run. -/
theorem run_pos_mono (sense : Bool) (A : Machine α k q) (w : List α)
    (ρ : List (Config k q)) (hρ : IsRun sense A w ρ) (i j : ℕ) (hij : i ≤ j)
    (hj : j < ρ.length) (h : Fin k) :
    (ρ[i]'(lt_of_le_of_lt hij hj)).pos h ≤ (ρ[j]).pos h := by
  refine pb_index_mono ρ (fun c => c.pos h) ?_ i j hij hj
  intro n hn
  exact pb_step_pos_le sense A w _ _ (hρ n hn) h

private theorem pb_run_pairwise (sense : Bool) (A : Machine α k q) (w : List α)
    (ρ : List (Config k q)) (hρ : IsRun sense A w ρ) :
    ρ.Pairwise (fun c d => ∀ h, c.pos h ≤ d.pos h) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _hi hj hij h
  exact run_pos_mono sense A w ρ hρ i j (le_of_lt hij) hj h

/-- Discarding entries of a tail never changes the order of the retained
configuration values. -/
private theorem pb_aux_sublist (ty : ℕ → ℕ) (c : Config k q)
    (l : List (Config k q)) : (patternAux ty c l).Sublist l := by
  induction l generalizing c with
  | nil => exact List.Sublist.slnil
  | cons d l ih =>
    by_cases he : typeVec ty d = typeVec ty c
    · rw [patternAux, if_pos he]
      exact (ih c).cons d
    · rw [patternAux, if_neg he]
      exact (ih d).cons_cons d

/-- The pattern is a sublist of the run, in the same order. -/
theorem pattern_sublist (ty : ℕ → ℕ) (ρ : List (Config k q)) :
    (pattern ty ρ).Sublist ρ := by
  cases ρ with
  | nil => exact List.Sublist.slnil
  | cons c l => exact (pb_aux_sublist ty c l).cons_cons c

/-- The pattern keeps the first entry, if any. -/
theorem pattern_head (ty : ℕ → ℕ) (ρ : List (Config k q)) :
    (pattern ty ρ).head? = ρ.head? := by
  cases ρ <;> rfl

/-- The type vectors along a pattern of a run are coordinatewise nondecreasing. -/
theorem pattern_typeVec_mono (sense : Bool) (A : Machine α k q) (w : List α)
    (ty : ℕ → ℕ) (hty : Monotone ty) (ρ : List (Config k q)) (hρ : IsRun sense A w ρ)
    (i j : ℕ) (hij : i ≤ j) (hj : j < (pattern ty ρ).length) (h : Fin k) :
    typeVec ty ((pattern ty ρ)[i]'(lt_of_le_of_lt hij hj)) h ≤
      typeVec ty ((pattern ty ρ)[j]) h := by
  rcases lt_or_eq_of_le hij with hlt | he
  · have hp : (pattern ty ρ).Pairwise (fun c d => ∀ x, c.pos x ≤ d.pos x) :=
      List.Pairwise.sublist (pattern_sublist ty ρ) (pb_run_pairwise sense A w ρ hρ)
    have hpos := (List.pairwise_iff_getElem.mp hp) i j (lt_trans hlt hj) hj hlt h
    exact hty hpos
  · subst j
    exact le_rfl

/-- Including the anchor, each pair of adjacent retained configurations
has distinct type vectors. In the equal-type case the anchor is kept
unchanged; in the different-type case the new entry becomes the anchor. -/
private theorem pb_aux_chain (ty : ℕ → ℕ) (c : Config k q)
    (l : List (Config k q)) :
    (c :: patternAux ty c l).IsChain (fun a b => typeVec ty a ≠ typeVec ty b) := by
  induction l generalizing c with
  | nil => exact List.isChain_singleton c
  | cons d l ih =>
    by_cases he : typeVec ty d = typeVec ty c
    · rw [patternAux, if_pos he]
      exact ih c
    · rw [patternAux, if_neg he]
      exact List.isChain_cons_cons.mpr ⟨Ne.symm he, ih d⟩

/-- Consecutive entries of a pattern have different type vectors. -/
theorem pattern_typeVec_ne (ty : ℕ → ℕ) (ρ : List (Config k q)) (i : ℕ)
    (hi : i + 1 < (pattern ty ρ).length) :
    typeVec ty (pattern ty ρ)[i] ≠ typeVec ty (pattern ty ρ)[i + 1] := by
  have hc : (pattern ty ρ).IsChain (fun a b => typeVec ty a ≠ typeVec ty b) := by
    cases ρ with
    | nil => exact List.IsChain.nil
    | cons c l => exact pb_aux_chain ty c l
  exact (List.isChain_iff_getElem.mp hc) i hi

/-- The counting potential is the sum of the zero-based head types. -/
private def pbPotential (ty : ℕ → ℕ) (c : Config k q) : ℕ :=
  ∑ h : Fin k, typeVec ty c h

/-- Coordinatewise monotonicity and a changed coordinate force a strict
increase in the potential. -/
private theorem pb_potential_lt (ty : ℕ → ℕ) (c d : Config k q)
    (hle : ∀ i, typeVec ty c i ≤ typeVec ty d i)
    (hne : typeVec ty c ≠ typeVec ty d) :
    pbPotential ty c < pbPotential ty d := by
  have hex : ∃ i : Fin k, typeVec ty c i < typeVec ty d i := by
    by_contra hh
    apply hne
    funext i
    exact le_antisymm (hle i) (le_of_not_gt (fun hi => hh ⟨i, hi⟩))
  obtain ⟨i, hi⟩ := hex
  unfold pbPotential
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩

/-- A retained transition increases the natural-number potential
strictly, even if several heads change types at once. -/
private theorem pb_pattern_potential_step (sense : Bool) (A : Machine α k q) (w : List α)
    (ty : ℕ → ℕ) (hty : Monotone ty) (ρ : List (Config k q)) (hρ : IsRun sense A w ρ)
    (i : ℕ) (hi : i + 1 < (pattern ty ρ).length) :
    pbPotential ty (pattern ty ρ)[i] < pbPotential ty (pattern ty ρ)[i + 1] := by
  apply pb_potential_lt
  · intro h
    exact pattern_typeVec_mono sense A w ty hty ρ hρ i (i + 1) (by omega) hi h
  · exact pattern_typeVec_ne ty ρ i hi

/-- All distinct indices of a pattern of a one-way run have different
type vectors under a monotone layout, not only consecutive indices. -/
theorem pattern_typeVec_ne_of_lt (sense : Bool) (A : Machine α k q) (w : List α)
    (ty : ℕ → ℕ) (hty : Monotone ty) (ρ : List (Config k q)) (hρ : IsRun sense A w ρ)
    (i j : ℕ) (hij : i < j) (hj : j < (pattern ty ρ).length) :
    typeVec ty ((pattern ty ρ)[i]'(lt_trans hij hj)) ≠ typeVec ty (pattern ty ρ)[j] := by
  have hi : i + 1 < (pattern ty ρ).length := by omega
  have hs := pb_pattern_potential_step sense A w ty hty ρ hρ i hi
  have hm := pb_index_mono (pattern ty ρ) (pbPotential ty)
    (fun n hn => (pb_pattern_potential_step sense A w ty hty ρ hρ n hn).le)
    (i + 1) j (by omega) hj
  have hlt : pbPotential ty (pattern ty ρ)[i] < pbPotential ty (pattern ty ρ)[j] :=
    lt_of_lt_of_le hs hm
  intro he
  exact (ne_of_lt hlt) (congrArg (fun v : Fin k → ℕ => ∑ h : Fin k, v h) he)

/-- A strictly increasing natural-valued list statistic is at least the
index at each entry, since its value at index zero is nonnegative. -/
private theorem pb_index_le_of_strict {β : Type} (l : List β) (f : β → ℕ)
    (hs : ∀ (i : ℕ) (hi : i + 1 < l.length), f l[i] < f l[i + 1])
    (i : ℕ) (hi : i < l.length) : i ≤ f l[i] := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have hp := ih (by omega)
    have hn := hs i hi
    omega

/-- A configuration whose head types are all below H has potential
at most k times H-1. This includes an empty head vector. -/
private theorem pb_potential_bound (ty : ℕ → ℕ) (H : ℕ) (c : Config k q)
    (hH : ∀ h, ty (c.pos h) < H) :
    pbPotential ty c ≤ k * (H - 1) := by
  unfold pbPotential
  calc
    (∑ h : Fin k, typeVec ty c h) ≤ ∑ _h : Fin k, (H - 1) := by
      apply Finset.sum_le_sum
      intro h _
      have hh := hH h
      change ty (c.pos h) ≤ H - 1
      omega
    _ = k * (H - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

/-- The potential bound actually requires neither an initial head
position nor a specified initial type: its initial value is
nonnegative, which suffices for the same upper bound. -/
private theorem pb_length_bound (sense : Bool) (A : Machine α k q) (w : List α)
    (ty : ℕ → ℕ) (hty : Monotone ty) (H : ℕ)
    (ρ : List (Config k q)) (hρ : IsRun sense A w ρ)
    (hH : ∀ c ∈ ρ, ∀ i, ty (c.pos i) < H) :
    (pattern ty ρ).length ≤ 1 + k * (H - 1) := by
  by_cases hz : (pattern ty ρ).length = 0
  · omega
  · let j := (pattern ty ρ).length - 1
    have hj : j < (pattern ty ρ).length := by
      dsimp [j]
      omega
    have hlo := pb_index_le_of_strict (pattern ty ρ) (pbPotential ty)
      (pb_pattern_potential_step sense A w ty hty ρ hρ) j hj
    have hm : (pattern ty ρ)[j] ∈ pattern ty ρ :=
      List.mem_iff_getElem.mpr ⟨j, hj, rfl⟩
    have hm' : (pattern ty ρ)[j] ∈ ρ := (pattern_sublist ty ρ).subset hm
    have hhi := pb_potential_bound ty H ((pattern ty ρ)[j])
      (hH ((pattern ty ρ)[j]) hm')
    have hjle : j ≤ k * (H - 1) := hlo.trans hhi
    dsimp [j] at hjle
    omega

/-- Length bound of a pattern: at most 1 + k (H-1) entries. The run starts at the initial
configuration, all cells it visits have type below H, and the cell 0 has type 0. -/
theorem pattern_length_le (sense : Bool) (A : Machine α k q) (w : List α) (ty : ℕ → ℕ)
    (hty : Monotone ty) (H : ℕ) (_hty0 : ty 0 = 0)
    (ρ : List (Config k q)) (hρ : IsRun sense A w ρ) (_h0 : ρ.head? = some (initial A))
    (hH : ∀ c ∈ ρ, ∀ i, ty (c.pos i) < H) :
    (pattern ty ρ).length ≤ 1 + k * (H - 1) :=
  pb_length_bound sense A w ty hty H ρ hρ hH

/-- With its anchor included, a compressed tail still represents the
type vector of every configuration in the original anchored list. -/
private theorem pb_aux_cover (ty : ℕ → ℕ) (c : Config k q)
    (l : List (Config k q)) (e : Config k q) (he : e ∈ c :: l) :
    ∃ d ∈ c :: patternAux ty c l, typeVec ty d = typeVec ty e := by
  induction l generalizing c with
  | nil =>
    have hc : e = c := List.mem_singleton.mp he
    subst e
    exact ⟨c, List.mem_cons_self, rfl⟩
  | cons d l ih =>
    rcases List.mem_cons.mp he with hec | het
    · subst e
      exact ⟨c, List.mem_cons_self, rfl⟩
    · by_cases hs : typeVec ty d = typeVec ty c
      · rw [patternAux, if_pos hs]
        rcases List.mem_cons.mp het with hed | hel
        · subst e
          exact ⟨c, List.mem_cons_self, hs.symm⟩
        · exact ih c (List.mem_cons_of_mem c hel)
      · rw [patternAux, if_neg hs]
        obtain ⟨z, hz, htype⟩ := ih d het
        exact ⟨z, List.mem_cons_of_mem c hz, htype⟩

/-- Every configuration of the run has the type vector of some entry
of the pattern. No monotonicity assumption is needed for coverage. -/
theorem typeVec_mem_pattern (ty : ℕ → ℕ) (ρ : List (Config k q)) (c : Config k q)
    (hc : c ∈ ρ) : ∃ d ∈ pattern ty ρ, typeVec ty d = typeVec ty c := by
  cases ρ with
  | nil => simp at hc
  | cons e l => exact pb_aux_cover ty e l c hc

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.run_pos_mono
#print axioms Agafonov.MultiheadLanguage.pattern_sublist
#print axioms Agafonov.MultiheadLanguage.pattern_head
#print axioms Agafonov.MultiheadLanguage.pattern_typeVec_mono
#print axioms Agafonov.MultiheadLanguage.pattern_typeVec_ne
#print axioms Agafonov.MultiheadLanguage.pattern_typeVec_ne_of_lt
#print axioms Agafonov.MultiheadLanguage.pattern_length_le
#print axioms Agafonov.MultiheadLanguage.typeVec_mem_pattern
