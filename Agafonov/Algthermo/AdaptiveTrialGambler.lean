import Agafonov.Algthermo.AdaptiveTrialCapital
import Agafonov.Algthermo.AdaptiveTrailerCandidates
import Agafonov.AdaptiveEmbedding

/-!
# Trial betting with one physical trailer

The lookahead controller carries the finite trial memory. The wager
is selected from the stored side word and current pre-read state.
The logarithm of capital is the sum of completed trial rewards,
up to one uniformly bounded potential term and the finite warm-up.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators Classical
noncomputable section

def trialCandidate {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (L K : ℕ) (U : List (Fin b)) (n : ℕ) : Prop :=
  K≤n ∧ trailerArrival G x n=true ∧
    List.ofFn (trailerWindow G x L n)=U

private theorem trialCount_reward_succ (P : ℕ → Prop) (n : ℕ) (a : ℝ) :
    (retained P (n+1) : ℝ)*a =
      (retained P n : ℝ)*a+(if P n then a else 0) := by
  rw [retained_succ,Nat.cast_add,add_mul]
  by_cases h : P n
  · simp [h]
  · simp [h]

/-- A one-trailer controller realizes the disjoint-trial logarithmic
reward formula with a uniform lower additive constant. -/
theorem exists_trialLogCapital {b q M : ℕ}
    (hb : 2≤b) (hM : 0<M)
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (L K : ℕ) (hK : 0<K)
    (hfit : G.position x K 0+(L+1)≤K)
    (U : List (Fin b)) (W : Fin q → Fin M → Fin b) :
    let P := trialCandidate G x L K U
    let p := trialPlan hM W P (G.betState x) x
    ∃ r, ∃ H : AdaptiveMultiheadGambler (Fin b) (Fin r) 1,
      (∀ n, 0<H.finiteNormalizedCapital (prefixList x n)) ∧
      ∃ C : ℝ, ∀ n≥K,
        C+(retained (fun t => trialFinishes (p t)) n : ℝ)*
            Real.log (trialBalance b M M false : ℝ) +
          (retained (fun t => trialFails W (p t) (x t)) n : ℝ)*
            (Real.log (trialBalance b M M true : ℝ) -
              Real.log (trialBalance b M M false : ℝ)) ≤
          Real.log (H.finiteNormalizedCapital (prefixList x n)) := by
  classical
  let P := trialCandidate G x L K U
  let p := trialPlan hM W P (G.betState x) x
  let m := trialMemoryRun hM W P (G.betState x) x
  let Cnd (B : Fin (L+1) → Fin b) (f : Bool) : Bool :=
    decide (f=true ∧ List.ofFn B=U)
  let Θ (r : TrialMemory q M) (s : Fin q) (B : Fin (L+1) → Fin b)
      (f : Bool) (a : Fin b) : TrialMemory q M :=
    trialAdvanceMemory W (trialChoose hM r s (Cnd B f)) a
  let R := TrailerLookaheadState b q L K (TrialMemory q M)
  let weights (r : R) (a : Fin b) : ℚ :=
    match r with
    | Sum.inl _ => trialWager W none a
    | Sum.inr z =>
        trialWager W (trialChoose hM z.2.2.2 z.1 (Cnd z.2.1 z.2.2.1)) a
  have hwpos (r : R) (a : Fin b) : 0<weights r a := by
    cases r with
    | inl i => exact trialWager_pos hb hM W none a
    | inr z => exact trialWager_pos hb hM W _ a
  have hwfair (r : R) : (∑ a,weights r a)=1 := by
    cases r with
    | inl i => exact trialWager_fair hb hM W none
    | inr z => exact trialWager_fair hb hM W _
  obtain ⟨H,hbet,htrace⟩ := exists_trailerLookahead G x L K hK hfit
    (none : TrialMemory q M) Θ weights (fun r a => (hwpos r a).le) hwfair
  have hcand (n : ℕ) (hn : K≤n) :
      Cnd (trailerWindow G x L n) (trailerArrival G x n) = decide (P n) := by
    dsimp only [Cnd]
    apply decide_eq_decide.mpr
    exact ⟨fun h => ⟨hn,h⟩, fun h => h.2⟩
  have hplan (n : ℕ) :
      trialChoose hM (m n) (G.betState x n) (decide (P n)) = p n := rfl
  have hbefore : ∀ n<K, ¬ P n := by
    intro n hn hp
    exact (Nat.not_le_of_gt hn) hp.1
  have hmem : ∀ t, lookaheadExtra G x K (none : TrialMemory q M) Θ t =
      m (K+t) := by
    intro t
    induction t with
    | zero =>
        exact (trialMemoryRun_idle_before hM W P (G.betState x) x
          K hbefore K le_rfl).symm
    | succ t ih =>
        change Θ (lookaheadExtra G x K none Θ t)
          (G.betState x (K+t)) (trailerWindow G x L (K+t))
          (trailerArrival G x (K+t)) (x (K+t)) = m (K+t+1)
        rw [ih]
        change trialAdvanceMemory W
          (trialChoose hM (m (K+t)) (G.betState x (K+t))
            (Cnd (trailerWindow G x L (K+t)) (trailerArrival G x (K+t))))
          (x (K+t)) = m (K+t+1)
        rw [hcand (K+t) (Nat.le_add_right K t)]
        calc
          _ = trialAdvanceMemory W (p (K+t)) (x (K+t)) :=
            congrArg (fun z => trialAdvanceMemory W z (x (K+t))) (hplan (K+t))
          _ = _ := (trialMemoryRun_succ hM W P (G.betState x) x (K+t)).symm
  have hwager (t : ℕ) :
      H.bet (H.betState x (K+t)) (x (K+t)) =
        trialWager W (p (K+t)) (x (K+t)) := by
    rw [hbet,(htrace t).1]
    change trialWager W
      (trialChoose hM (lookaheadExtra G x K none Θ t)
        (G.betState x (K+t))
        (Cnd (trailerWindow G x L (K+t)) (trailerArrival G x (K+t))))
      (x (K+t)) = _
    rw [hmem t,hcand (K+t) (Nat.le_add_right K t),hplan (K+t)]
  have hpos (n : ℕ) : 0<H.finiteNormalizedCapital (prefixList x n) :=
    adaptiveCapital_pos_of_bets hb H (fun r a => by rw [hbet]; exact hwpos r a) x n
  let F (n : ℕ) := Real.log (H.finiteNormalizedCapital (prefixList x n))
  let g := Real.log (trialBalance b M M false : ℝ)
  let d := Real.log (trialBalance b M M true : ℝ)-g
  let T : ℕ → ℕ := retained (fun t => trialFinishes (p t))
  let B : ℕ → ℕ := retained (fun t => trialFails W (p t) (x t))
  let V (n : ℕ) := Real.log (trialPotential b (m n) : ℝ)
  let C := F K-(T K : ℝ)*g-(B K : ℝ)*d-V K
  have hstep (t : ℕ) : F (K+t+1)=F (K+t)+
      Real.log (((b : ℚ)*trialWager W (p (K+t)) (x (K+t)) : ℚ) : ℝ) := by
    let n := K+t
    change Real.log (H.finiteNormalizedCapital (prefixList x (n+1))) =
      Real.log (H.finiteNormalizedCapital (prefixList x n)) + _
    rw [AdaptiveMultiheadGambler.prefixList_snoc',H.finiteNormalizedCapital_snoc,
      H.finiteBetState_prefix]
    have hfactor : H.factor (H.betState x n) (x n) =
        (((b : ℚ)*trialWager W (p n) (x n) : ℚ) : ℝ) := by
      unfold AdaptiveMultiheadGambler.factor
      rw [Fintype.card_fin,hwager t,Rat.cast_mul,Rat.cast_natCast]
    rw [hfactor]
    have hmul : (0 : ℝ) <
        (((b : ℚ)*trialWager W (p n) (x n) : ℚ) : ℝ) := by
      have hbq : (0 : ℚ)<b := by exact_mod_cast (show 0<b by omega)
      exact_mod_cast mul_pos hbq (trialWager_pos hb hM W (p n) (x n))
    rw [Real.log_mul (hpos n).ne' hmul.ne']
  have heq : ∀ t, F (K+t)=C+(T (K+t) : ℝ)*g+(B (K+t) : ℝ)*d+V (K+t) := by
    intro t
    induction t with
    | zero =>
        simp only [Nat.add_zero]
        dsimp [C]
        ring
    | succ t ih =>
        let n := K+t
        have hs := trialLog_step hb hM W (p n) (x n)
        have hp : trialPotential b (p n)=trialPotential b (m n) :=
          trialPotential_choose hb hM _ _ _
        have hm : m (n+1)=trialAdvanceMemory W (p n) (x n) :=
          trialMemoryRun_succ hM W P (G.betState x) x n
        rw [hp,← hm] at hs
        change Real.log (((b : ℚ)*trialWager W (p n) (x n) : ℚ) : ℝ)+V n =
          (if trialFinishes (p n) then g else 0)+
            (if trialFails W (p n) (x n) then d else 0)+V (n+1) at hs
        have ht : (T (n+1) : ℝ)*g=(T n : ℝ)*g+
            (if trialFinishes (p n) then g else 0) :=
          trialCount_reward_succ _ n g
        have hf : (B (n+1) : ℝ)*d=(B n : ℝ)*d+
            (if trialFails W (p n) (x n) then d else 0) :=
          trialCount_reward_succ _ n d
        change F (n+1)=C+(T (n+1) : ℝ)*g+(B (n+1) : ℝ)*d+V (n+1)
        calc
          _ = F n+Real.log (((b : ℚ)*trialWager W (p n) (x n) : ℚ) : ℝ) :=
            hstep t
          _ = C+(T n : ℝ)*g+(B n : ℝ)*d+
              (Real.log (((b : ℚ)*trialWager W (p n) (x n) : ℚ) : ℝ)+V n) := by
            rw [show F n=C+(T n : ℝ)*g+(B n : ℝ)*d+V n from ih]
            ring
          _ = _ := by rw [hs,ht,hf]; ring
  obtain ⟨A,hA⟩ := trialPotential_log_lower (b:=b) (q:=q) (M:=M)
  let e := Fintype.equivFin R
  let J := reindexAdaptive H e
  have hcap (n : ℕ) : J.finiteNormalizedCapital (prefixList x n) =
      H.finiteNormalizedCapital (prefixList x n) := by
    unfold AdaptiveMultiheadGambler.finiteNormalizedCapital
      AdaptiveMultiheadGambler.finiteFactors
    change ((reindexAdaptive H e).wordTrace (prefixList x n)).factors.prod =
      (H.wordTrace (prefixList x n)).factors.prod
    rw [reindexAdaptive_trace]
  refine ⟨Fintype.card R,J,?_,C+A,?_⟩
  · intro n
    rw [hcap n]
    exact hpos n
  intro n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [hcap]
  change C+A+(T (K+t) : ℝ)*g+(B (K+t) : ℝ)*d≤F (K+t)
  rw [heq]
  calc
    _ = C+(T (K+t) : ℝ)*g+(B (K+t) : ℝ)*d+A := by ring
    _ ≤ _ := add_le_add le_rfl (hA (m (K+t)))

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.exists_trialLogCapital
