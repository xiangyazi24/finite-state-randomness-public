module
public import Agafonov.MultiheadHierarchyAlmostSure
public import Agafonov.MultiheadHierarchyBlockGeometry
public import Agafonov.MultiheadHierarchyBadFraction
public import Agafonov.MultiheadHierarchyBlockFactor
public import Agafonov.MultiheadGamblerAlphabet
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Summable forbidden prefixes for rational multi-head gamblers

Huang, Li, Lutz, and Lutz, *Multi-Head Finite-State Dimension*,
Theorem 5.1, item 4.2a.

For each rational gambler code, a block geometry supplies one slope,
one inverse-depth bound, and a common cutoff. The bad-prefix set is
transported from the geometry's dependent block length to the canonical
length n+1. Its fraction is unchanged by this transport. The geometric
estimate then gives summability, and nonbad prefixes yield the required
capital recurrence.
-/

namespace Agafonov

open MultiheadSequenceMap

private def prefixWordEquiv {m n : ℕ} (h : m = n) :
    (Fin (m + 1) → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun w := fun i => w (Fin.cast (congrArg Nat.succ h).symm i)
  invFun w := fun i => w (Fin.cast (congrArg Nat.succ h) i)
  left_inv w := by
    funext i
    simp
  right_inv w := by
    funext i
    simp

private def castBadPrefix {m n : ℕ} (h : m = n)
    (S : Finset (Fin (m + 1) → Bool)) :
    Finset (Fin (n + 1) → Bool) :=
  S.map (prefixWordEquiv h).toEmbedding

private theorem mem_castBadPrefix {m n : ℕ} (h : m = n)
    (S : Finset (Fin (m + 1) → Bool))
    (w : Fin (n + 1) → Bool) :
    w ∈ castBadPrefix h S ↔ (prefixWordEquiv h).symm w ∈ S := by
  change w ∈ S.map (prefixWordEquiv h).toEmbedding ↔
    (prefixWordEquiv h).symm w ∈ S
  constructor
  · intro hw
    obtain ⟨v, hv, hvw⟩ := Finset.mem_map.mp hw
    change prefixWordEquiv h v = w at hvw
    have hv' : v = (prefixWordEquiv h).symm w := by
      calc
        v = (prefixWordEquiv h).symm (prefixWordEquiv h v) := by simp
        _ = (prefixWordEquiv h).symm w :=
          congrArg (prefixWordEquiv h).symm hvw
    rw [hv'] at hv
    exact hv
  · intro hw
    apply Finset.mem_map.mpr
    refine ⟨(prefixWordEquiv h).symm w, hw, ?_⟩
    simp

private theorem prefixWordEquiv_symm_pfx {m n : ℕ} (h : m = n)
    (R : ℕ → Bool) :
    (prefixWordEquiv h).symm
      (MultiheadEventualAvoidance.pfx R (n + 1)) =
        MultiheadEventualAvoidance.pfx R (m + 1) := by
  funext i
  simp [prefixWordEquiv, MultiheadEventualAvoidance.pfx]

private theorem fraction_castBadPrefix {m n : ℕ} (h : m = n)
    (S : Finset (Fin (m + 1) → Bool)) :
    MultiheadEventualAvoidance.fraction (n + 1) (castBadPrefix h S) =
      MultiheadEventualAvoidance.fraction (m + 1) S := by
  cases h
  simp [castBadPrefix, prefixWordEquiv,
    MultiheadEventualAvoidance.fraction]

/-- Every validated rational gambler code admits a summable family of
forbidden prefixes whose complement satisfies its block capital
recurrence for a parity selection containing the missing direction
(Theorems 5.1 and 6.1). -/
theorem selected_badFamily_exists {h : ℕ} (hh : 1 ≤ h)
    (code : Code (h - 1)) (selection : Fin h → Finset (Fin h))
    (hmem : ∀ j, j ∈ selection j) :
    ∃ j, Nonempty (StreamBadFamily code (selectedHierarchyStream h (selection j))) := by
  classical
  let p : ℕ := (hierarchyPrimeSchedule h).schedule.period
  have hp : 2 ≤ p :=
    (hierarchyPrimeSchedule h).period_prime.two_le
  have hetaQ : 0 < code.eta := code.property.2.2
  obtain ⟨d, hd⟩ := choose_depth p hp code.eta hetaQ
  let eta : ℝ := (code.eta : ℝ)
  have heta : 0 < eta := by
    dsimp [eta]
    exact_mod_cast hetaQ
  let eps : ℝ := ((p : ℝ)⁻¹) ^ (d + 1)
  have heps : eps < eta / 2 := by
    dsimp [eps, eta]
    exact hd
  let G : MultiheadGambler Bool (Fin code.t) (Fin code.q) (h - 1) :=
    code.G.reindexAlphabet boolFinTwo.symm
  let geo : SelectedBlockGeometry G d selection :=
    Classical.choice (selectedBlockGeometry_exists hh G d selection hmem)
  let L : ℕ → ℕ := fun n => n + 1 - blockStart geo.gamma n
  let B : ℝ := (Fintype.card (Fin code.q) : ℝ) * (2 : ℝ) ^ geo.c
  let Bad : (n : ℕ) → Finset (Fin (n + 1) → Bool) :=
    fun n =>
      if hn : geo.cutoff ≤ n then
        castBadPrefix (geo.data_at n hn).1
          (MultiheadHierarchyPrefixEvent.badPrefix (geo.data n hn) G eta)
      else
        ∅

  have hq0 : (0 : ℚ) ≤ geo.gamma :=
    le_trans (by norm_num : (0 : ℚ) ≤ 1 / 2) geo.gamma_half.le
  have hg0 : (0 : ℝ) ≤ (geo.gamma : ℝ) := by
    exact_mod_cast hq0
  have hg1 : (geo.gamma : ℝ) < 1 := by
    exact_mod_cast geo.gamma_lt
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity

  have hL : ∀ n, geo.cutoff ≤ n →
      (1 - (geo.gamma : ℝ)) * (n : ℝ) ≤ (L n : ℝ) := by
    intro n _hn
    let f : ℕ := ⌊(geo.gamma : ℝ) * (n : ℝ)⌋₊
    have hf : (f : ℝ) ≤ (geo.gamma : ℝ) * (n : ℝ) := by
      dsimp [f]
      exact Nat.floor_le (mul_nonneg hg0 (Nat.cast_nonneg n))
    have hgn : (geo.gamma : ℝ) * (n : ℝ) ≤ (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right hg1.le (Nat.cast_nonneg (α := ℝ) n)
      linarith
    have hfn : f ≤ n := by
      exact_mod_cast (le_trans hf hgn)
    have hLn : L n = n - f := by
      dsimp [L, blockStart, f]
      omega
    rw [hLn, Nat.cast_sub hfn]
    nlinarith [hf]

  have hbad : ∀ n, geo.cutoff ≤ n →
      MultiheadEventualAvoidance.fraction (n + 1) (Bad n) ≤
        B * (2 : ℝ) ^ (1 - (eta - eps) * (L n : ℝ)) := by
    intro n hn
    let C : MultiheadHierarchyExpansion.BlockData h := geo.data n hn
    have hdata := geo.data_at n hn
    have hcastFrac :
        MultiheadEventualAvoidance.fraction (n + 1) (Bad n) =
          MultiheadEventualAvoidance.fraction (C.n + 1)
            (MultiheadHierarchyPrefixEvent.badPrefix C G eta) := by
      dsimp [Bad]
      rw [dite_eq_left hn]
      exact fraction_castBadPrefix hdata.1 _
    have hperiod : (C.primes.schedule.period : ℝ) = (p : ℝ) := by
      rw [geo.primes_at n hn]
    have hdC : C.d = d := hdata.2.1
    have hlen : C.length = L n := by
      have hba := MultiheadHierarchyExpansion.BlockData.b_add_length C
      have hn' : C.n = n := hdata.1
      have hb' : C.b = blockStart geo.gamma n := hdata.2.2.1
      dsimp [L]
      omega
    calc
      MultiheadEventualAvoidance.fraction (n + 1) (Bad n) =
          MultiheadEventualAvoidance.fraction (C.n + 1)
            (MultiheadHierarchyPrefixEvent.badPrefix C G eta) := hcastFrac
      _ ≤ (Fintype.card (Fin code.q) : ℝ) * (2 : ℝ) ^ geo.c *
          (2 : ℝ) ^ (1 - (eta -
            ((C.primes.schedule.period : ℝ) ^ (C.d + 1))⁻¹) *
              (C.length : ℝ)) :=
        badPrefix_fraction_le C G geo.c hdata.2.2.2 eta
          (fun u => geo.external_at n hn u)
      _ = B * (2 : ℝ) ^ (1 - (eta - eps) * (L n : ℝ)) := by
        rw [hperiod, hdC, hlen]
        simp [B, eps, inv_pow, Fintype.card_fin]

  have hsummable :
      Summable (fun n =>
        MultiheadEventualAvoidance.fraction (n + 1) (Bad n)) :=
    summable_bad_of_geometric
      (fun n => n + 1) Bad (geo.gamma : ℝ) eta eps B geo.cutoff
      hg1 heta heps hB L hL hbad

  refine ⟨geo.direction, ⟨{
    gamma := geo.gamma
    gamma_nonneg := le_trans (by norm_num : (0 : ℚ) ≤ 1 / 2)
      geo.gamma_half.le
    gamma_lt := geo.gamma_lt
    start := geo.cutoff
    Bad := Bad
    summable := hsummable
    good_rec := ?_
  }⟩⟩
  intro R n hn hnot
  let C : MultiheadHierarchyExpansion.BlockData h := geo.data n hn
  have hdata := geo.data_at n hn
  have hnotPrefix :
      MultiheadEventualAvoidance.pfx R (C.n + 1) ∉
        MultiheadHierarchyPrefixEvent.badPrefix C G eta := by
    intro hmem
    have hmemCast :
        MultiheadEventualAvoidance.pfx R (n + 1) ∈
          castBadPrefix hdata.1
            (MultiheadHierarchyPrefixEvent.badPrefix C G eta) := by
      apply (mem_castBadPrefix hdata.1 _ _).2
      rw [prefixWordEquiv_symm_pfx]
      exact hmem
    have hbadmem :
        MultiheadEventualAvoidance.pfx R (n + 1) ∈ Bad n := by
      simpa [Bad, hn] using hmemCast
    exact hnot hbadmem

  have hfac :
      MultiheadHierarchyBlockBets.streamFactor G
        (F C.primes.schedule C.selected R) C.b C.length ≤
          (2 : ℝ) ^ (eta * (C.length : ℝ)) :=
    le_of_not_gt (fun hlt =>
      hnotPrefix
        ((MultiheadHierarchyPrefixEvent.mem_badPrefix_iff C G eta R).2 hlt))

  let Y' : ℕ → Bool :=
    F (hierarchyPrimeSchedule h).schedule (selection geo.direction) R
  have hY : Y' = F C.primes.schedule C.selected R := by
    change F (hierarchyPrimeSchedule h).schedule (selection geo.direction) R =
      F C.primes.schedule C.selected R
    rw [← geo.primes_at n hn, ← geo.selected_at n hn]
  have hfac' :
      MultiheadHierarchyBlockBets.streamFactor G Y' C.b C.length ≤
        (2 : ℝ) ^ (eta * (C.length : ℝ)) := by
    rw [hY]
    exact hfac

  have hblock :=
    finiteCapital_block_le C G Y' (c₀ := (1 : ℝ))
      (by norm_num) eta hfac'
  have hblock' :
      G.finiteCapital 1 (prefixList Y' (n + 1)) ≤
        G.finiteCapital 1 (prefixList Y' C.b) *
          (2 : ℝ) ^ (eta * (C.length : ℝ)) := by
    have hn' : C.n = n := hdata.1
    rw [hn'] at hblock
    exact hblock

  have hstream :
      boolFinTwo.symm ∘ selectedHierarchyStream h (selection geo.direction) R = Y' := by
    funext m
    simp [Y', selectedHierarchyStream, Function.comp_def]
  have htrans (m : ℕ) :
      G.finiteCapital 1 (prefixList Y' m) =
        code.G.finiteCapital 1
          (prefixList (selectedHierarchyStream h (selection geo.direction) R) m) := by
    change (code.G.reindexAlphabet boolFinTwo.symm).finiteCapital 1
      (prefixList Y' m) =
        code.G.finiteCapital 1
          (prefixList (selectedHierarchyStream h (selection geo.direction) R) m)
    rw [← hstream]
    exact code.G.reindexAlphabet_finiteCapital boolFinTwo.symm
      (selectedHierarchyStream h (selection geo.direction) R) 1 m

  have hlenNat : C.length = n + 1 - blockStart geo.gamma n := by
    have hba := MultiheadHierarchyExpansion.BlockData.b_add_length C
    have hn' : C.n = n := hdata.1
    have hb' : C.b = blockStart geo.gamma n := hdata.2.2.1
    omega
  have hb_le : blockStart geo.gamma n ≤ n + 1 := by
    have hn' : C.n = n := hdata.1
    have hb' : C.b = blockStart geo.gamma n := hdata.2.2.1
    have := C.b_le_n
    omega
  have hlenR :
      (C.length : ℝ) =
        (n : ℝ) - (⌊(geo.gamma : ℝ) * (n : ℝ)⌋₊ : ℝ) := by
    rw [hlenNat, Nat.cast_sub hb_le]
    simp only [blockStart, Nat.cast_add, Nat.cast_one]
    ring

  change code.G.finiteCapital 1
      (prefixList (selectedHierarchyStream h (selection geo.direction) R) (n + 1)) ≤
    code.G.finiteCapital 1
      (prefixList (selectedHierarchyStream h (selection geo.direction) R) (blockStart geo.gamma n)) *
        (2 : ℝ) ^ ((code.eta : ℝ) *
          ((n : ℝ) -
            (⌊(geo.gamma : ℝ) * (n : ℝ)⌋₊ : ℝ)))
  calc
    code.G.finiteCapital 1
        (prefixList (selectedHierarchyStream h (selection geo.direction) R) (n + 1)) =
      G.finiteCapital 1 (prefixList Y' (n + 1)) :=
        (htrans (n + 1)).symm
    _ ≤ G.finiteCapital 1 (prefixList Y' C.b) *
        (2 : ℝ) ^ (eta * (C.length : ℝ)) := hblock'
    _ = code.G.finiteCapital 1
        (prefixList (selectedHierarchyStream h (selection geo.direction) R) (blockStart geo.gamma n)) *
          (2 : ℝ) ^ ((code.eta : ℝ) *
            ((n : ℝ) -
              (⌊(geo.gamma : ℝ) * (n : ℝ)⌋₊ : ℝ))) := by
        rw [htrans C.b, hdata.2.2.1, hlenR]

/-- The full parity transform has a summable bad-prefix family for each code
(Theorem 5.1). -/
theorem badFamily_exists {h : ℕ} (hh : 1 ≤ h) (code : Code (h - 1)) :
    Nonempty (BadFamily code) := by
  obtain ⟨_, hfamily⟩ :=
    selected_badFamily_exists hh code (fun _ => Finset.univ) Finset.mem_univ
  exact hfamily

end Agafonov
