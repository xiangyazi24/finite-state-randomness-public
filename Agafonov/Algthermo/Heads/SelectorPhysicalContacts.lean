module
public import Agafonov.Algthermo.Heads.SelectorPhysicalGridTail
public import Agafonov.Algthermo.Heads.SelectorSignedContact
@[expose] public section

/-!
# Physical contacts along the contiguous copied pair interval

The adaptive all-head estimate in *Selection-based multi-head
Kamae–Weiss* (§3.14.12–15) compares each moving trailer with the
source position of a matched retained pair. Its lag relative to the
front is monotone; the signed centered clock displacement controls
all such contacts simultaneously.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

/-- The physical gap of any unit-speed trailer is nondecreasing. -/
theorem adaptiveSignedGap_monotone {r k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (x : ℕ → Fin 2) (i : Fin k) : Monotone (fun n : ℕ => (n : ℤ)-((G.run x n).2 i : ℤ)) := by
  apply monotone_nat_of_le_succ
  intro n
  have H : (G.run x (n+1)).2 i ≤ (G.run x n).2 i+1 := by
    rw [AdaptiveMultiheadGambler.run]
    exact Nat.add_le_add_left (Bool.toNat_le _) _
  omega

/-- A uniformly bounded and locally sparse paired physical delay
is close to only the indicated number of actual trailer positions. -/
theorem selectorPhysicalContacts_count {q r k : ℕ} (R : SelectionRule 2 1 (Fin q))
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (x : ℕ → Fin 2)
    (source front : ℕ → ℕ) (a b N M count width radius : ℕ) (hwidth : 0 < width)
    (hmono : Monotone front)
    (hcuts : ∀ i < count, a ≤ source i ∧ source i ≤ a+N ∧ b ≤ front i ∧ front i ≤ b+M ∧
      adaptiveFlag R x (source i) ∧ adaptiveFlag R x (front i) ∧
      retained (adaptiveFlag R x) (source i) = retained (adaptiveFlag R x) a+2*i ∧
      retained (adaptiveFlag R x) (front i) = retained (adaptiveFlag R x) b+2*i)
    (hRange : ∀ i < count, |(front i : ℤ)-source i-((b : ℤ)-a)| ≤ (radius : ℤ))
    (p e : ℝ) (hp : 0 ≤ p) (he : 0 ≤ e)
    (hlocal : ∀ start L : ℕ, ∀ lo : ℤ, start+L ≤ count → |lo| ≤ (radius : ℤ) →
      (((Finset.Ico start (start+L)).filter (fun i => selectorPhysicalClockHit R x a b N M i lo (4*width))).card : ℝ) ≤ p*L+e) :
    (((Finset.range count).filter (fun i => ∃ j : Fin k,
      |((G.run x (front i)).2 j : ℤ)-source i| ≤ (width : ℤ))).card : ℝ) ≤
      (k : ℝ)*(p*count+((2*radius/(2*width)+1 : ℕ) : ℝ)*e) := by
  let lag (i : ℕ) := (front i : ℤ)-source i-((b : ℤ)-a)
  let gap (j : Fin k) (i : ℕ) := (front i : ℤ)-((G.run x (front i)).2 j : ℤ)-((b : ℤ)-a)
  have hg (j : Fin k) : Monotone (gap j) := by
    intro i l hi
    exact sub_le_sub_right ((adaptiveSignedGap_monotone G x j) (hmono hi)) _
  have hband (s L : ℕ) (z : ℤ) (hs : s+L ≤ count) (hz : |z| ≤ (radius : ℤ)) :
      (((Finset.Ico s (s+L)).filter (fun i => True ∧ z ≤ lag i ∧ lag i < z+4*(width : ℤ))).card : ℝ) ≤ p*L+e := by
    have hsub : (Finset.Ico s (s+L)).filter (fun i => True ∧ z ≤ lag i ∧ lag i < z+4*(width : ℤ)) ⊆
        (Finset.Ico s (s+L)).filter (fun i => selectorPhysicalClockHit R x a b N M i z (4*width)) := by
      intro i hi
      obtain ⟨hI,_,hlo,hhi⟩ := Finset.mem_filter.mp hi
      obtain ⟨ha,ha',hb,hb',hf,hg,hr₀,hr₁⟩ := hcuts i ((Finset.mem_Ico.mp hI).2.trans_le hs)
      let u := source i-a
      let v := front i-b
      have hu : a+u = source i := Nat.add_sub_of_le ha
      have hv : b+v = front i := Nat.add_sub_of_le hb
      have hd : (v : ℤ)-u = lag i := by
        dsimp only [u,v,lag]
        rw [Nat.cast_sub hb,Nat.cast_sub ha]
        ring
      exact Finset.mem_filter.mpr ⟨hI,u,by omega,v,by omega,hu.symm ▸ hf,hv.symm ▸ hg,
        hu.symm ▸ hr₀,hv.symm ▸ hr₁,by rw [hd]; exact hlo,by rw [hd]; push_cast; exact hhi⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hlocal s L z hs hz)
  have H := selectorSignedLag_anyContacts_le (fun _ => True) lag gap count width radius hwidth hg
    (fun i hi _ => hRange i hi) p e hp he (fun s L z hs hz => by
      convert hband s L z hs hz using 1
      apply congrArg (fun F : Finset ℕ => (F.card : ℝ))
      ext i
      simp only [Finset.mem_filter])
  have hset : (Finset.range count).filter (fun i => ∃ j : Fin k,
      |((G.run x (front i)).2 j : ℤ)-source i| ≤ (width : ℤ)) =
      (Finset.range count).filter (fun i => True ∧ ∃ j : Fin k, |lag i-gap j i| ≤ (width : ℤ)) := by
    ext i
    simp only [Finset.mem_filter,true_and]
    apply and_congr_right
    intro _
    apply exists_congr
    intro j
    have H' : lag i-gap j i = ((G.run x (front i)).2 j : ℤ)-source i := by dsimp [lag,gap]; ring
    rw [H']
  rw [hset]
  convert H using 1
  apply congrArg (fun F : Finset ℕ => (F.card : ℝ))
  ext i
  simp only [Finset.mem_filter]

/-- A watched trailer window at the start of a physical target
block meets the hidden source interval only if that trailer is
close to the source of the first copied odd letter at its read time. -/
theorem selectorPhysicalContact_of_block {r k : ℕ} (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (x : ℕ → Fin 2) (i : Fin k) (t L a c f W : ℕ) (hf : t ≤ f) (hf' : f < t+L)
    (_hc : a ≤ c) (hc' : c ≤ a+W)
    (hcontact : ¬ ((G.run x t).2 i+L < a ∨ c ≤ (G.run x t).2 i)) :
    |((G.run x f).2 i : ℤ)-a| ≤ (W+L : ℕ) := by
  have hmono : Monotone (fun n => (G.run x n).2 i) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [AdaptiveMultiheadGambler.run]
    exact Nat.le_add_right _ _
  have hgap : (t : ℤ)-((G.run x t).2 i : ℤ) ≤ (f : ℤ)-((G.run x f).2 i : ℤ) :=
    adaptiveSignedGap_monotone G x i hf
  have hpos : (G.run x f).2 i ≥ (G.run x t).2 i := hmono hf
  push Not at hcontact
  apply abs_le.mpr
  constructor <;> omega

end Agafonov.Algthermo.Heads
