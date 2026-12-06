module
public import Agafonov.Algthermo.SelectorCycles
@[expose] public section

/-!
# Equal-length returns of different displacement

The erased record chain of the blind separator (§2.3) has additive
relative movement. If returns to a fixed state have one common
average, the centered additive weight has a potential on its class.
Failure of that potential yields two same-length returns of different
displacement.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo

/-- Total additive weight emitted along the word from the given state. -/
def walkWeight {α Q : Type*} (step : Q → α → Q) (wt : Q → α → ℝ) : Q → List α → ℝ
  | _, [] => 0
  | q, a::w => wt q a + walkWeight step wt (step q a) w

/-- Additive walk weight splits at the state reached by the first word. -/
theorem walkWeight_append {α Q : Type*} (step : Q → α → Q) (wt : Q → α → ℝ)
    (q : Q) (u v : List α) :
    walkWeight step wt q (u++v) =
      walkWeight step wt q u + walkWeight step wt (u.foldl step q) v := by
  induction u generalizing q with
  | nil => simp [walkWeight]
  | cons a u ih =>
    simp only [List.cons_append, walkWeight, List.foldl_cons, ih, add_assoc]

private theorem walkWeight_repeat {α Q : Type*} (step : Q → α → Q) (wt : Q → α → ℝ)
    (q : Q) (u : List α) (hu : u.foldl step q = q) (n : ℕ) :
    let w := (List.replicate n u).flatten
    w.foldl step q = q ∧ w.length = n*u.length ∧
      walkWeight step wt q w = n * walkWeight step wt q u := by
  induction n with
  | zero => simp [walkWeight]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.foldl_append, hu, ih.1]
    · rw [List.length_append, ih.2.1, Nat.succ_mul]
      omega
    · rw [walkWeight_append, hu, ih.2.2, Nat.cast_succ]
      ring

private theorem potential_of_walkWeight_average {α Q : Type} (step : Q → α → Q)
    (wt : Q → α → ℝ) (C : Finset Q) (hC : ClosedLetterClass step C)
    (z : Q) (hz : z ∈ C) (d : ℝ)
    (havg : ∀ w : List α, w.foldl step z = z → walkWeight step wt z w = d*w.length) :
    ∃ H : Q → ℝ, ∀ q ∈ C, ∀ a, wt q a = d + H (step q a) - H q := by
  classical
  let access (q : Q) := if h : q ∈ C then Classical.choose (hC.2.2 z hz q h) else []
  let H (q : Q) := walkWeight step wt z (access q) - d*(access q).length
  have ha (q : Q) (hq : q ∈ C) : (access q).foldl step z = q := by
    simpa only [access,dite_eq_left hq] using Classical.choose_spec (hC.2.2 z hz q hq)
  refine ⟨H, fun q hq a => ?_⟩
  let p := step q a
  have hp : p ∈ C := hC.2.1 q hq a
  obtain ⟨v,hv⟩ := hC.2.2 p hp z hz
  have ha₁ := ha q hq
  have ha₂ := ha p hp
  have hl₁ : ((access q)++a::v).foldl step z = z := by
    simpa only [List.foldl_append, List.foldl_cons, ha₁, ← show p = step q a from rfl] using hv
  have hl₂ : ((access p)++v).foldl step z = z := by
    simpa only [List.foldl_append, ha₂] using hv
  have ht₁ := havg _ hl₁
  have ht₂ := havg _ hl₂
  simp only [walkWeight_append, ha₁, ha₂, walkWeight, List.length_append,
    List.length_cons, Nat.cast_add, Nat.cast_succ, ← show p = step q a from rfl] at ht₁ ht₂
  change wt q a = d + H p - H q
  dsimp [H]
  linarith only [ht₁,ht₂]

/-- In a communicating class with no drift potential, the same base
has two distinct nonempty returns of the same length and different
total additive weight. -/
theorem weightedReturns_of_no_potential {α Q : Type} [Nonempty α]
    (step : Q → α → Q) (wt : Q → α → ℝ) (C : Finset Q)
    (hC : ClosedLetterClass step C) (z : Q) (hz : z ∈ C)
    (hbad : ¬ ∃ d : ℝ, ∃ H : Q → ℝ, ∀ q ∈ C, ∀ a, wt q a = d + H (step q a) - H q) :
    ∃ u v : List α, 0 < u.length ∧ u.length = v.length ∧
      u.foldl step z = z ∧ v.foldl step z = z ∧ walkWeight step wt z u ≠ walkWeight step wt z v := by
  classical
  let a : α := Classical.choice inferInstance
  obtain ⟨b,hb⟩ := hC.2.2 (step z a) (hC.2.1 z hz a) z hz
  let u := a::b
  have hu : u.foldl step z = z := hb
  have hlu : 0 < u.length := by simp [u]
  let d : ℝ := walkWeight step wt z u / u.length
  have hn : ¬ ∀ w : List α, w.foldl step z = z → walkWeight step wt z w = d*w.length :=
    fun h => hbad ⟨d,potential_of_walkWeight_average step wt C hC z hz d h⟩
  push Not at hn
  obtain ⟨v,hv,hd⟩ := hn
  have hlv : 0 < v.length := by
    cases v with
    | nil => simp [walkWeight] at hd
    | cons => simp
  let U := (List.replicate v.length u).flatten
  let V := (List.replicate u.length v).flatten
  obtain ⟨hru,hlu',hwu⟩ := walkWeight_repeat step wt z u hu v.length
  obtain ⟨hrv,hlv',hwv⟩ := walkWeight_repeat step wt z v hv u.length
  change U.length = v.length*u.length at hlu'
  change V.length = u.length*v.length at hlv'
  refine ⟨U,V,by rw [hlu']; exact Nat.mul_pos hlv hlu, by rw [hlu',hlv',Nat.mul_comm],
    hru,hrv,?_⟩
  intro h
  change walkWeight step wt z U = walkWeight step wt z V at h
  change walkWeight step wt z U = (v.length : ℝ)*walkWeight step wt z u at hwu
  change walkWeight step wt z V = (u.length : ℝ)*walkWeight step wt z v at hwv
  rw [hwu,hwv] at h
  apply hd
  have hp : (0 : ℝ) < u.length := Nat.cast_pos.mpr hlu
  dsimp [d]
  calc
    _ = ((u.length : ℝ)*walkWeight step wt z v)/u.length := (mul_div_cancel_left₀ _ hp.ne').symm
    _ = (((v.length : ℝ)*walkWeight step wt z u) / u.length) :=
      congrArg (fun t : ℝ => t/u.length) h.symm
    _ = _ := by ring

end Agafonov.Algthermo.Heads
