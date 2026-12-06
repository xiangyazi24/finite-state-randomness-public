module
public import Agafonov.Algthermo.Heads.FairPrefixFrequency
public import Agafonov.Algthermo.Heads.PairingFlagRuns
public import Agafonov.Algthermo.Heads.PairingMaskTimes
public import Agafonov.Algthermo.Heads.PredictableBits
@[expose] public section

/-!
# Fair sampled masks on the pairing tape

The three-head separation (§4) uses two independent flag streams for the
alarm clock. The power-of-two mask addresses are predictable from
the earlier flags. The count estimates give infinitely many
opportunities, whose mask bits have limiting frequency one half.
-/

namespace Agafonov.Algthermo.Heads

open Filter MeasureTheory Topology
open scoped ENNReal Classical

noncomputable section

/-- Root labels for the two flag streams of the pairing construction. -/
abbrev PairingFlagRoots := Fin 2 × ℕ

def firstFlag (z : PairingFlagRoots → Fin 2) (n : ℕ) : Fin 2 := z (0,n)
def secondFlag (z : PairingFlagRoots → Fin 2) (n : ℕ) : Fin 2 := z (1,n)

/-- A dyadic lower clock bound gives unbounded pair count. -/
theorem pairingCount_unbounded_of_dyadic (A B : ℕ → Fin 2)
    (h : ∀ᶠ j : ℕ in atTop, 2^j/(3*j+1) ≤ (pairingRun A B (2^j)).2.2) :
    ∀ r, ∃ n, r ≤ (pairingRun A B n).2.2 := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h
  have hpow (n : ℕ) (hn : 4 ≤ n) : n*n ≤ 2^n := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hn
    subst n
    clear hn
    induction d with
    | zero => decide
    | succ d ih =>
      let n := 4+d
      have hn : 4 ≤ n := Nat.le_add_right _ _
      have hmul : 4*n ≤ n*n := Nat.mul_le_mul_right _ hn
      have hstep : (n+1)*(n+1) ≤ 2*(n*n) := by nlinarith only [hn,hmul]
      change (n+1)*(n+1) ≤ 2^(n+1)
      rw [pow_succ, Nat.mul_comm (2^n) 2]
      exact hstep.trans (Nat.mul_le_mul_left _ ih)
  intro r
  let j := max J (4*r+4)
  have hj : 4*r+4 ≤ j := le_max_right _ _
  have hr : r*(3*j+1) ≤ j*j := by
    calc
      _ ≤ r*(4*j) := Nat.mul_le_mul_left _ (by omega)
      _ = (4*r)*j := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hp : r ≤ 2^j/(3*j+1) := (Nat.le_div_iff_mul_le (by omega)).2
    (hr.trans (hpow j (by omega)))
  exact ⟨2^j,hp.trans (hJ j (le_max_left _ _))⟩

private def maskRootPast (n : ℕ) : Finset PairingFlagRoots :=
  ((Finset.range n).image (fun t => (0,t))) ∪ ((Finset.range n).image (fun t => (1,t)))

def maskSample (z : PairingFlagRoots → Fin 2) (j : ℕ) : Fin 2 :=
  firstFlag z (Nat.nth (pairingMaskTime (firstFlag z) (secondFlag z)) j)

private theorem pairingMask_infinite_ae :
    ∀ᵐ z ∂(fairRootLaw PairingFlagRoots),
      Set.Infinite {n | pairingMaskTime (firstFlag z) (secondFlag z) n} := by
  have hinj (i : Fin 2) : Function.Injective (fun n : ℕ => (i,n)) :=
    fun _ _ he => congrArg Prod.snd he
  filter_upwards [pairing_ae_dyadic_count (fun n => (0,n)) (fun n => (1,n))
    (hinj 0) (hinj 1)] with z hz
  exact pairingMaskTime_infinite _ _ (pairingCount_unbounded_of_dyadic _ _ hz)

private theorem pairingMask_uniform (n : ℕ) (w : Fin n → Fin 2) :
    fairRootLaw PairingFlagRoots {z | (fun i => maskSample z i.val) = w} = ((2 : ℝ≥0∞)⁻¹)^n := by
  let v (t : ℕ) := if ht : t < n then w ⟨t,ht⟩ else 0
  have he : {z | (fun i => maskSample z i.val) = w} = {z | ∀ t < n, maskSample z t = v t} := by
    ext z
    constructor
    · intro h t ht
      simpa only [v,dite_eq_left ht] using congrFun h ⟨t,ht⟩
    · intro h
      funext i
      exact (h i.val i.isLt).trans (dite_eq_left i.isLt)
  have hmono : Monotone maskRootPast := by
    intro m n hmn
    exact Finset.union_subset_union (Finset.image_subset_image (Finset.range_mono hmn))
      (Finset.image_subset_image (Finset.range_mono hmn))
  have hnew (k : ℕ) : (0,k) ∉ maskRootPast k := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
      have ht' := Finset.mem_range.mp ht
      have he' := congrArg Prod.snd he
      omega
    · obtain ⟨t,ht,he⟩ := Finset.mem_image.mp h
      exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst he)
  have hold (t k : ℕ) (ht : t < k) : (0,t) ∈ maskRootPast k :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr ht,rfl⟩))
  have hloc (k : ℕ) (x y : PairingFlagRoots → Fin 2) (h : ∀ i ∈ maskRootPast k, x i = y i) :
      pairingMaskTime (firstFlag x) (secondFlag x) k ↔ pairingMaskTime (firstFlag y) (secondFlag y) k := by
    apply pairingMaskTime_prefix_eq
    · exact fun t ht => h _ (hold t k ht)
    · exact fun t ht => h _ (Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr ht,rfl⟩)))
  rw [he]
  exact predictableRoot_prefix_mass maskRootPast hmono _ hnew hold _ hloc pairingMask_infinite_ae v n

/-- Almost surely the active masks among the first `n` eligible ranks
have limiting frequency one half. -/
theorem pairingMask_ae_half :
    ∀ᵐ z ∂(fairRootLaw PairingFlagRoots),
      Tendsto (fun n : ℕ => (stepBlockCount (maskSample z) [1] 1 0 n : ℝ) / n)
        atTop (𝓝 (1/2 : ℝ)) :=
  ae_half_of_fair_prefix _ _ (fun n w => (pairingMask_uniform n w).le)

end
end Agafonov.Algthermo.Heads
