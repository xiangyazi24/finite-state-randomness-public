module
public import Agafonov.Algthermo.Heads.SelectorPhysicalPairMatch
public import Agafonov.Algthermo.Heads.SelectorGatedSource
@[expose] public section

/-!
# The gated source matches the physical paired-clock interface

The actual stage of *Selection-based multi-head Kamae–Weiss*
(§3.14.12) uses a fresh first half, a fresh quiet corridor and a
contiguous aligned copy phase in the second half. Its paired
physical histories have the raw values required by the free cylinder.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

/-- The geometric stage's first half has no active copied positions. -/
theorem selectorGatedTape_firstHalf_fresh {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j : ℕ) (hK : 2 ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (n : ℕ) (hu : u.length ≤ n) (ha : corridorStageStart K j ≤ n)
    (hb : n < corridorStageStart K j+corridorStageWidth K j/2) :
    selectorGatedTape R K M P u raw n = raw n := by
  have hpow : StrictMono (fun i : ℕ => K^i) := pow_right_strictMono₀ (by omega : 1 < K)
  have hnext (i : ℕ) : corridorStageStart K i+corridorStageWidth K i ≤ corridorStageStart K (i+1) := by
    unfold corridorStageStart corridorStageWidth
    rw [show K^((i+1)+1) = K*K^(i+1) from pow_succ' _ _]
    have H := hpow.monotone (Nat.le_succ i)
    change K^i ≤ K^(i+1) at H
    have hmul := Nat.mul_le_mul_right (K^(i+1)) hK
    omega
  apply selectorGatedTape_eq_fresh R K M P u raw n hu
  intro i
  rcases lt_trichotomy i j with h|rfl|h
  · exact Or.inr ((hnext i).trans ((hpow.monotone (by omega : i+2 ≤ j+1)).trans ha))
  · exact Or.inl hb
  · exact Or.inl (hb.trans_le ((Nat.add_le_add_left (Nat.div_le_self _ _) _).trans
      ((hnext j).trans ((hpow.monotone (by omega : j+2 ≤ i+1)).trans (Nat.le_add_right _ _)))))

/-- A physical letter which is unretained or at an even output rank
is fresh in the gated tape, including the active second half. -/
theorem selectorGatedTape_nonOdd_fresh {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P : ℕ) (u : List (Fin 2)) (raw : ℕ → Fin 2) (n : ℕ) (hu : u.length ≤ n)
    (h : let x := selectorGatedTape R K M P u raw; ¬ (adaptiveFlag R x n ∧ retained (adaptiveFlag R x) n%2 = 1)) :
    selectorGatedTape R K M P u raw n = raw n := by
  let x := selectorGatedTape R K M P u raw
  let w := prefixList x n
  let y := corridorPhysicalPrefix w
  have hw : w.length = n := prefix_length x n
  have hy (i : ℕ) (hi : i < n) : y i = x i := corridorPhysicalPrefix_get x hi
  have hflag : adaptiveFlag R y n ↔ adaptiveFlag R x n := by
    unfold adaptiveFlag
    rw [selectionRun_congr_prefix R x y n hy]
  have hcount : (selectedWord y (adaptiveFlag R y) n).length = retained (adaptiveFlag R x) n := by
    rw [selectedWord_congr_physical_prefix R x y n hy,selectedWord_length]
  have hcopy : selectorGatedCopy R K M P w = none := by
    unfold selectorGatedCopy
    split
    next =>
      dsimp only
      split
      next hyes =>
        exfalso
        apply h
        have h₀ : adaptiveFlag R y w.length := hyes.2.1
        have h₁ : (selectedWord y (adaptiveFlag R y) w.length).length%2 = 1 := hyes.2.2.1
        rw [hw] at h₀ h₁
        exact ⟨hflag.mp h₀,by rwa [hcount] at h₁⟩
      next => rfl
    next => rfl
  have H := selectorGatedTape_next R K M P u raw n hu
  change x n = (selectorGatedCopy R K M P w).getD (raw n) at H
  rw [hcopy] at H
  exact H

/-- A unit-speed trailer advances at most once per physical round. -/
theorem selectorPhysicalPosition_growth {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (a n : ℕ) : (R.run x (a+n)).2 0 ≤ (R.run x a).2 0+n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show a+(n+1) = a+n+1 by omega,selectorPhysicalMove_position]
      have h := Bool.toNat_le (selectorPhysicalMove R x (a+n))
      omega

/-- The exact gated tape supplies a matched pair whenever the
source and front intervals are inside the fresh and contiguous
copy portions of one open stage. The constant-lag premise is a
statement about the actual sparse cursor on that interval. -/
theorem selectorGatedTape_physicalMatch {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (K M P j : ℕ) (hM : 0 < M) (hK : 4*M ≤ K) (u : List (Fin 2)) (raw : ℕ → Fin 2)
    (hu : u.length ≤ corridorStageStart K j+corridorStageWidth K j)
    (a b n m : ℕ) :
    let A := corridorStageStart K (j+1)
    let W := corridorStageWidth K (j+1)
    let H := A+W
    let x := selectorGatedTape R K M P u raw
    let y := output x (adaptiveFlag R x)
    let r₀ := retained (adaptiveFlag R x) a
    let r₁ := retained (adaptiveFlag R x) b
    let l := (R.run x a).2 0
    let p := (R.run x b).2 0
    let s := selectorFreeState R x a
    let t := selectorFreeState R x b
    let v₀ := selectorPhysicalHistory R x (fun i => raw (H+2*(i-a))) a n
    let v₁ := selectorPhysicalHistory R x (fun i => raw (H+2*(i-b)+1)) b m
    corridorStageGate K M (j+1) ((R.run x A).2 0) →
    A ≤ a → a+n ≤ A+W/2 → A+W/2 ≤ b → b+m ≤ H → r₀%2 = 0 → r₁%2 = 1 →
    (∀ i < m, ∀ k : ℕ, adaptiveFlag R x (b+i) → retained (adaptiveFlag R x) (b+i) = r₁+2*k →
      sparseSelectorSource P y ((retained (adaptiveFlag R x) (b+i))/2) = r₀/2+k ∧
      r₀+2*k < retained (adaptiveFlag R x) (A+W/2)) →
    SelectorPhysicalPairMatch R x raw s t v₀ v₁ a b l p H := by
  intro A W H x y r₀ r₁ l p s t v₀ v₁ hgate ha hmid hb hend hr₀ hr₁ hlag
  have hK₂ : 2 ≤ K := by omega
  have hquiet := corridorStageGate_quiet K M j ((R.run x A).2 0) hM hK hgate
  have hlen₀ : v₀.length = n := selectorPhysicalHistory_length _ _ _ _ _
  have hlen₁ : v₁.length = m := selectorPhysicalHistory_length _ _ _ _ _
  have hmono := selectorPhysicalPosition_monotone R x
  have hprev : u.length ≤ A := by
    have H' := (hquiet.2.2 0 (Nat.zero_le _)).2
    have H₀ := hquiet.1
    omega
  have hpos : (R.run x (b+m)).2 0 ≤ (R.run x A).2 0+W := by
    have H' := selectorPhysicalPosition_growth R x A (b+m-A)
    rw [Nat.add_sub_of_le (by omega : A ≤ b+m)] at H'
    omega
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hlen₀]
  · rw [hlen₁]
  · rw [hlen₁]
    have H' := (hquiet.2.2 W le_rfl).2
    omega
  · intro i hlo hhi
    rw [hlen₁] at hhi
    have hlow : (R.run x A).2 0 ≤ i := (hmono ha).trans hlo.le
    have hhigh : i ≤ (R.run x A).2 0+W := hhi.trans hpos
    have H' := selectorGatedTape_corridor_fresh R K M P j ((R.run x A).2 0) hM hK u raw hu hgate
      (i-(R.run x A).2 0) (by omega)
    rwa [Nat.add_sub_of_le hlow] at H'
  · intro i hi
    rw [hlen₀] at hi
    exact selectorGatedTape_firstHalf_fresh R K M P (j+1) hK₂ u raw (a+i) (by omega) (by omega) (by omega)
  · intro i hi k hf hr
    rw [hlen₁] at hi
    obtain ⟨hsrc,hsrcMid⟩ := hlag i hi k hf hr
    have hrank : 2*sparseSelectorSource P y ((retained (adaptiveFlag R x) (b+i))/2) = r₀+2*k := by
      rw [hsrc]
      omega
    have hnew : retained (adaptiveFlag R x) A ≤ 2*sparseSelectorSource P y ((retained (adaptiveFlag R x) (b+i))/2) := by
      rw [hrank]
      have H' := retainedMonotone (adaptiveFlag R x) ha
      omega
    have hOdd : retained (adaptiveFlag R x) (b+i)%2 = 1 := by omega
    have H' := selectorGatedTape_selected_copy R K M P (j+1) (b+i) hK₂ u raw (by omega)
      (by omega) (by omega) hgate hf hOdd hnew (hrank.symm ▸ hsrcMid)
    have hletter := H'.2
    rw [output_at_selected x (adaptiveFlag R x) _ hf,hrank] at hletter
    exact hletter
  · intro i hi hno
    rw [hlen₁] at hi
    apply selectorGatedTape_nonOdd_fresh R K M P u raw (b+i) (by omega)
    change ¬ (adaptiveFlag R x (b+i) ∧ retained (adaptiveFlag R x) (b+i)%2 = 1)
    rintro ⟨hf,ho⟩
    have H' := retainedMonotone (adaptiveFlag R x) (Nat.le_add_right b i)
    let k := (retained (adaptiveFlag R x) (b+i)-r₁)/2
    exact hno ⟨k,hf,by dsimp [k]; omega⟩

end Agafonov.Algthermo.Heads
