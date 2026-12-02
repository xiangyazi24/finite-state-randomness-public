import Agafonov.Algthermo.SelectorNormalSymbols
import Agafonov.Algthermo.QuotaReplayQueue
import Agafonov.Algthermo.ObservationWindowSimulation

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped Classical BigOperators

noncomputable section

/-- Equal physical durations have uniformly comparable production
counts under bounded discrepancy, including the initial transient. -/
theorem discrepancyEqualIntervalBound (P : ℕ → Prop)
    (hP : BoundedDiscrepancy P) :
    ∃ B : ℕ, ∀ a c d : ℕ, retained P (c + d) - retained P c ≤
      retained P (a + d) - retained P a + B := by
  obtain ⟨δ, K, _, hK⟩ := hP
  obtain ⟨B, hB⟩ := exists_nat_gt (4 * K)
  refine ⟨B, ?_⟩
  intro a c d
  let A := retained P (a + d) - retained P a
  let E := retained P (c + d) - retained P c
  have ha0 : retained P a ≤ retained P (a + d) :=
    retainedMonotone P (Nat.le_add_right _ _)
  have hc0 : retained P c ≤ retained P (c + d) :=
    retainedMonotone P (Nat.le_add_right _ _)
  have ha := abs_le.mp (discrepancy_interval δ K hK a d)
  have hc := abs_le.mp (discrepancy_interval δ K hK c d)
  rw [← Nat.cast_sub ha0] at ha
  rw [← Nat.cast_sub hc0] at hc
  change -(2 * K) ≤ (A : ℝ) - δ * (d : ℝ) ∧
    (A : ℝ) - δ * (d : ℝ) ≤ 2 * K at ha
  change -(2 * K) ≤ (E : ℝ) - δ * (d : ℝ) ∧
    (E : ℝ) - δ * (d : ℝ) ≤ 2 * K at hc
  have haneg : -((A : ℝ) - δ * (d : ℝ)) ≤ 2 * K := by
    simpa only [neg_neg] using neg_le_neg ha.1
  have halow : δ * (d : ℝ) ≤ (A : ℝ) + 2 * K := by
    calc
      _ = (A : ℝ) + (-((A : ℝ) - δ * (d : ℝ))) := by ring
      _ ≤ _ := add_le_add le_rfl haneg
  have hchigh : (E : ℝ) ≤ δ * (d : ℝ) + 2 * K := by
    calc
      _ = δ * (d : ℝ) + ((E : ℝ) - δ * (d : ℝ)) := by ring
      _ ≤ _ := add_le_add le_rfl hc.2
  have h : (E : ℝ) ≤ (A : ℝ) + (B : ℝ) := by
    calc
      _ ≤ δ * (d : ℝ) + 2 * K := hchigh
      _ ≤ ((A : ℝ) + 2 * K) + 2 * K := add_le_add halow le_rfl
      _ = (A : ℝ) + 4 * K := by ring
      _ ≤ _ := add_le_add le_rfl hB.le
  change E ≤ A + B
  exact_mod_cast h

/-- One output state, the physical leader's selector state, and one
selector state and bounded FIFO for each trailing head. -/
abbrev SelectorReplayState (q r k C : ℕ) :=
  Fin r × Fin q × (Fin k → Fin q) × (Fin k → ReplayRegister (Fin 2) C)

/-- The replay machine uses only the bounded registers. Its transition
is total, including on tapes where the queue invariant does not hold.
Selection and wagering are decided before the current physical read. -/
def selectorReplayMachine {q r k : ℕ}
    (S : Selector (Fin 2) (Fin q))
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k) (C : ℕ) :
    AdaptiveMultiheadGambler (Fin 2) (SelectorReplayState q r k C) k where
  alphabet_card := G.alphabet_card
  start := (G.start, S.start, fun _ => S.start, fun _ => ⟨[], by simp⟩)
  step st obs a :=
    let scan : Fin k → Bool := fun i => decide ((st.2.2.2 i).val.length < C)
    let v := G.step st.1 (fun i => (st.2.2.2 i).val.head?.getD a) a
    let keep := S.keep st.2.1
    ((if keep then v.1 else st.1,
      S.step st.2.1 a,
      fun i => if scan i then S.step (st.2.2.1 i) (obs i) else st.2.2.1 i,
      fun i => replayRegisterStep C (st.2.2.2 i) (scan i)
        (S.keep (st.2.2.1 i)) (keep && v.2 i) (obs i)),
      scan)
  bet st a := if S.keep st.2.1 then G.bet st.1 a
    else (uniformAdaptive (b := 2) (by decide) k).bet 0 a
  bet_nonneg st a := by
    split_ifs
    · exact G.bet_nonneg st.1 a
    · exact (uniformAdaptive (b := 2) (by decide) k).bet_nonneg 0 a
  bet_sum st := by
    by_cases h : S.keep st.2.1 = true
    · simp only [if_pos h]
      exact G.bet_sum st.1
    · simp only [if_neg h]
      exact (uniformAdaptive (b := 2) (by decide) k).bet_sum 0

private theorem selectorReplayState_succ {q : ℕ}
    (S : Selector (Fin 2) (Fin q)) (x : ℕ → Fin 2) (n : ℕ) :
    S.run S.start (prefixList x (n + 1)) =
      S.step (S.run S.start (prefixList x n)) (x n) := by
  rw [AdaptiveMultiheadGambler.prefixList_snoc', Selector.run_append]
  rfl

/-- Under an equal-interval bound the replay machine has exactly the
normalized output capital at every physical time, without a warm-up. -/
theorem selectorReplayMachine_capital {q r k : ℕ}
    (S : Selector (Fin 2) (Fin q))
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (x : ℕ → Fin 2) (B : ℕ)
    (hcompare : ∀ a c d : ℕ,
      retained (selectorPhysicalFlag S x) (c + d) - retained (selectorPhysicalFlag S x) c ≤
        retained (selectorPhysicalFlag S x) (a + d) - retained (selectorPhysicalFlag S x) a + B) :
    ∀ n, (selectorReplayMachine S G (B + 2)).finiteNormalizedCapital (prefixList x n) =
      G.finiteNormalizedCapital
        (prefixList (output x (selectorPhysicalFlag S x)) (retained (selectorPhysicalFlag S x) n)) := by
  classical
  let P := selectorPhysicalFlag S x
  let y := output x P
  let C := B + 2
  let H := selectorReplayMachine S G C
  let σ : ℕ → Fin q := fun n => S.run S.start (prefixList x n)
  let D : Fin k → ℕ → ℕ := fun i n => G.position y (retained P n) i
  let p : Fin k → ℕ → ℕ := fun i => quotaReplayCursor P (D i) C
  have hz : retained P 0 = 0 := by simp [retained]
  have hσ (n : ℕ) : σ (n + 1) = S.step (σ n) (x n) :=
    selectorReplayState_succ S x n
  have hflag (n : ℕ) : S.keep (σ n) = decide (P n) := by
    by_cases hp : P n
    · have hk : S.keep (σ n) = true := hp
      exact hk.trans (decide_eq_true hp).symm
    · have hk : S.keep (σ n) = false := by
        cases he : S.keep (σ n) with
        | false => rfl
        | true => exact (hp he).elim
      exact hk.trans (decide_eq_false hp).symm
  have hD (i : Fin k) : ReplayConsumption P (D i) :=
    replayConsumption_adaptive G x P i
  have hready (i : Fin k) (n : ℕ) :
      D i n ≤ retained P (p i n) ∧
        (p i n < n → D i n < retained P (p i n)) :=
    quotaReplayCursor_ready P (D i) (hD i) B C le_rfl hcompare n
  have hcapacity (i : Fin k) (n : ℕ) :
      retained P (p i n) ≤ D i n + C :=
    quotaReplayCursor_capacity P (D i) (hD i) C n
  have hlen (i : Fin k) (n : ℕ) :
      (quotaReplayContents x P (D i) C n).length ≤ C := by
    rw [quotaReplayContents_length]
    change retained P (p i n) - D i n ≤ C
    have hc := hcapacity i n
    omega
  let reg : Fin k → ℕ → ReplayRegister (Fin 2) C :=
    fun i n => ⟨quotaReplayContents x P (D i) C n, hlen i n⟩
  let st : ℕ → SelectorReplayState q r k C := fun n =>
    (G.betState y (retained P n), σ n, fun i => σ (p i n), fun i => reg i n)
  have hrun : ∀ n, H.run x n = (st n, fun i => p i n) := by
    intro n
    induction n with
    | zero =>
        apply Prod.ext
        · apply Prod.ext
          · change G.start = G.betState y (retained P 0)
            rw [hz]
            rfl
          · apply Prod.ext
            · rfl
            · apply Prod.ext
              · rfl
              · funext i
                apply Subtype.ext
                change [] = quotaReplayContents x P (D i) C 0
                symm
                apply List.length_eq_zero_iff.mp
                rw [quotaReplayContents_length]
                change retained P 0 - D i 0 = 0
                simp only [hz, Nat.zero_sub]
        · rfl
    | succ n ih =>
        let scan : Fin k → Bool := fun i => decide ((reg i n).val.length < C)
        let v := G.step (G.betState y (retained P n))
          (fun i => (reg i n).val.head?.getD (x n)) (x n)
        let keep := S.keep (σ n)
        have hpstep (i : Fin k) : p i (n + 1) = p i n + (scan i).toNat := by
          change quotaReplayCursor P (D i) C (n + 1) = p i n + (scan i).toNat
          rw [quotaReplayCursor]
          change (if retained P (p i n) < D i n + C then p i n + 1 else p i n) =
            p i n + (scan i).toNat
          by_cases hp : retained P (p i n) < D i n + C
          · have hl : (reg i n).val.length < C :=
              (quotaReplayContents_scan x P (D i) C n (hready i n).1).2 hp
            have hs : scan i = true := by
              change decide ((reg i n).val.length < C) = true
              simp [hl]
            rw [if_pos hp, hs]
            rfl
          · have hl : ¬ (reg i n).val.length < C :=
              fun hh => hp ((quotaReplayContents_scan x P (D i) C n
                (hready i n).1).1 hh)
            have hs : scan i = false := by
              change decide ((reg i n).val.length < C) = false
              simp [hl]
            rw [if_neg hp, hs]
            rfl
        have hv :
            (if keep then v.1 else G.betState y (retained P n),
              fun i => D i n + (keep && v.2 i).toNat) =
              G.run y (retained P (n + 1)) := by
          by_cases hp : P n
          · have hk : keep = true := hp
            have hread :
                (fun i => (reg i n).val.head?.getD (x n)) =
                  (fun i => y (G.position y (retained P n) i)) := by
              funext i
              exact quotaReplayContents_read x P (D i) C n hp
                (hready i n).1 (hready i n).2
            have ha : x n = y (retained P n) := (output_at_selected x P n hp).symm
            have hv' : v = G.step (G.betState y (retained P n))
                (fun i => y (G.position y (retained P n) i)) (y (retained P n)) := by
              dsimp only [v]
              rw [hread, ha]
            rw [retained_succ, if_pos hp, hk, hv']
            rfl
          · have hk : keep = false := by
              cases he : keep with
              | false => rfl
              | true => exact (hp he).elim
            rw [retained_succ, if_neg hp, Nat.add_zero, hk]
            rfl
        have hconsume (i : Fin k) :
            (keep && v.2 i).toNat = D i (n + 1) - D i n := by
          have he := congrFun (congrArg Prod.snd hv) i
          change D i n + (keep && v.2 i).toNat = D i (n + 1) at he
          omega
        have hstep :
            (H.step (st n) (fun i => x (p i n)) (x n)).1 = st (n + 1) := by
          apply Prod.ext
          · change (if keep then v.1 else G.betState y (retained P n)) =
                G.betState y (retained P (n + 1))
            exact congrArg Prod.fst hv
          · apply Prod.ext
            · change S.step (σ n) (x n) = σ (n + 1)
              exact (hσ n).symm
            · apply Prod.ext
              · funext i
                change (if scan i then S.step (σ (p i n)) (x (p i n))
                  else σ (p i n)) = σ (p i (n + 1))
                rw [hpstep i]
                cases scan i
                · rfl
                · exact (hσ (p i n)).symm
              · funext i
                change replayRegisterStep C (reg i n) (scan i)
                  (S.keep (σ (p i n))) (keep && v.2 i) (x (p i n)) = reg i (n + 1)
                rw [hflag (p i n)]
                exact quotaReplayRegister_step x P (D i) C n
                  (hready i n).1 ((hD i).2 n).1 (hlen i n) (hlen i (n + 1))
                  (keep && v.2 i) (hconsume i)
        change (let z := H.run x n
                let t := H.step z.1 (fun i => x (z.2 i)) (x n)
                (t.1, fun i => z.2 i + (t.2 i).toNat)) =
          (st (n + 1), fun i => p i (n + 1))
        rw [ih]
        apply Prod.ext hstep
        funext i
        change p i n + (scan i).toNat = p i (n + 1)
        exact (hpstep i).symm
  change ∀ n, H.finiteNormalizedCapital (prefixList x n) =
    G.finiteNormalizedCapital (prefixList y (retained P n))
  intro n
  induction n with
  | zero =>
      change H.finiteNormalizedCapital [] =
        G.finiteNormalizedCapital (prefixList y (retained P 0))
      rw [hz, prefix_zero, H.finiteNormalizedCapital_nil, G.finiteNormalizedCapital_nil]
  | succ n ih =>
      have hs : H.betState x n = st n := congrArg Prod.fst (hrun n)
      have hf : H.factor (st n) (x n) =
          if P n then G.factor (G.betState y (retained P n)) (x n) else 1 := by
        by_cases hp : P n
        · have hk : S.keep (σ n) = true := hp
          have hb : H.bet (st n) (x n) =
              G.bet (G.betState y (retained P n)) (x n) := by
            change (if S.keep (σ n) then G.bet (G.betState y (retained P n)) (x n)
              else (uniformAdaptive (b := 2) (by decide) k).bet 0 (x n)) = _
            exact if_pos hk
          rw [if_pos hp]
          unfold AdaptiveMultiheadGambler.factor
          rw [hb]
        · have hk : ¬ S.keep (σ n) = true := hp
          have hb : H.bet (st n) (x n) =
              (uniformAdaptive (b := 2) (by decide) k).bet 0 (x n) := by
            change (if S.keep (σ n) then G.bet (G.betState y (retained P n)) (x n)
              else (uniformAdaptive (b := 2) (by decide) k).bet 0 (x n)) = _
            exact if_neg hk
          rw [if_neg hp]
          unfold AdaptiveMultiheadGambler.factor
          rw [hb]
          exact uniformAdaptive_factor (b := 2) (by decide) k 0 (x n)
      rw [AdaptiveMultiheadGambler.prefixList_snoc', H.finiteNormalizedCapital_snoc,
        H.finiteBetState_prefix, hs, ih, hf]
      by_cases hp : P n
      · simp only [retained_succ, if_pos hp]
        have ha : y (retained P n) = x n := output_at_selected x P n hp
        rw [AdaptiveMultiheadGambler.prefixList_snoc', G.finiteNormalizedCapital_snoc,
          G.finiteBetState_prefix, ha]
      · simp only [retained_succ, if_neg hp, Nat.add_zero, mul_one]

/-- Same-head finite replay compiler for a finite one-head selector. -/
theorem exists_selectorReplay_capital {q r k : ℕ}
    (S : Selector (Fin 2) (Fin q))
    (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (x : ℕ → Fin 2) (hd : BoundedDiscrepancy (selectorPhysicalFlag S x)) :
    ∃ t : ℕ, ∃ H : AdaptiveMultiheadGambler (Fin 2) (Fin t) k,
      ∀ n, H.finiteNormalizedCapital (prefixList x n) =
        G.finiteNormalizedCapital
          (prefixList (output x (selectorPhysicalFlag S x)) (retained (selectorPhysicalFlag S x) n)) := by
  obtain ⟨B, hB⟩ := discrepancyEqualIntervalBound _ hd
  let H := selectorReplayMachine S G (B + 2)
  let e := Fintype.equivFin (SelectorReplayState q r k (B + 2))
  refine ⟨Fintype.card (SelectorReplayState q r k (B + 2)), reindexAdaptive H e, ?_⟩
  intro n
  have hcap : (reindexAdaptive H e).finiteNormalizedCapital (prefixList x n) =
      H.finiteNormalizedCapital (prefixList x n) := by
    unfold AdaptiveMultiheadGambler.finiteNormalizedCapital
      AdaptiveMultiheadGambler.finiteFactors
    rw [reindexAdaptive_trace]
  exact hcap.trans (selectorReplayMachine_capital S G x B hB n)

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.discrepancyEqualIntervalBound
#print axioms Agafonov.Algthermo.selectorReplayMachine_capital
#print axioms Agafonov.Algthermo.exists_selectorReplay_capital
