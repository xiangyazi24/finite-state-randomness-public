import Agafonov.Algthermo.CounterFiniteState
import Agafonov.Algthermo.FiniteTurnTrace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Finite-state mass inclusion for bounded counters

The counter realization of a rational finite-state gambler leaves
all counters at zero and reproduces every pre-read wager. Exact
word-mass agreement transfers both success notions to the bounded
counter class.
-/

namespace Agafonov.Algthermo.Storage

open Filter
open scoped BigOperators ENNReal
noncomputable section

/-- The product of actual finite-state wagers equals source mass
times capital, at every initial state. -/
private theorem finiteMass_product {Q : Type}
    (F : WeightedGambler fairLaw Q) (q : Q) (w : Word) :
    fairLaw.wordMass w * F.capital q w =
      ∏ r : Fin w.length, F.wager (F.run q (w.take r.val)) (w.get r) := by
  induction w generalizing q with
  | nil => simp [LetterDistribution.wordMass,WeightedGambler.capital]
  | cons a w ih =>
      change fairLaw.wordMass (a::w) * F.capital q (a::w) =
        ∏ r : Fin (w.length+1),
          F.wager (F.run q ((a::w).take r.val)) ((a::w).get r)
      rw [Fin.prod_univ_succ]
      change fairLaw.wordMass (a::w) * F.capital q (a::w) =
        F.wager q a * ∏ r : Fin w.length,
          F.wager (F.run (F.step q a) (w.take r.val)) (w.get r)
      rw [← ih (F.step q a),LetterDistribution.wordMass_cons,WeightedGambler.capital]
      unfold WeightedGambler.wager
      ring

/-- The finite-state counter realization has exactly the weighted
finite-state word mass. In particular it is defined at every rank. -/
theorem finiteWagerCounter_mass_eq_finiteMass {Q : Type} {q m : ℕ}
    (F : WeightedGambler fairLaw Q) (e : Q ≃ Fin q)
    (β : Q → Bit → ℚ)
    (hβ : ∀ p a, 0 ≤ β p a) (hsum : ∀ p, ∑ a, β p a = 1)
    (hfactor : ∀ p a, F.factor p a = (β p a : ℝ) / fairLaw.prob a)
    (w : Word) :
    (finiteWagerCounter (m:=m) (e F.start)
      (fun p a => e (F.step (e.symm p) a))
      (fun p a => β (e.symm p) a)
      (fun p a => hβ (e.symm p) a)
      (fun p => hsum (e.symm p))).wordMass w = finiteMass F w := by
  classical
  let G : CounterGambler m := finiteWagerCounter (e F.start)
    (fun p a => e (F.step (e.symm p) a))
    (fun p a => β (e.symm p) a)
    (fun p a => hβ (e.symm p) a)
    (fun p => hsum (e.symm p))
  let M := G.toCounterMachine.control
  change G.wordMass w = finiteMass F w
  have htrace : ∀ r ≤ w.length, M.trace w r =
      some ((e (F.run F.start (w.take r)),fun _ => 0),r) := by
    intro r
    induction r with
    | zero =>
        intro _
        rfl
    | succ r ih =>
        intro hr
        have hrlt : r < w.length := by omega
        have hp := ih hrlt.le
        have hs : M.silent (e (F.run F.start (w.take r)),fun _ => 0) =
            false := rfl
        have hw : w[r]? = some w[r] := List.getElem?_eq_getElem hrlt
        have ha : M.advance
            (e (F.run F.start (w.take r)),fun _ => 0) (some w[r]) =
            some (e (F.step (F.run F.start (w.take r)) w[r]),fun _ => 0) := by
          change
            (some (e (F.step (e.symm (e (F.run F.start (w.take r)))) w[r]),
              fun _ : Fin m => (0 : ℕ)) : Option (Fin q × (Fin m → ℕ))) =
            some (e (F.step (F.run F.start (w.take r)) w[r]),
              fun _ : Fin m => (0 : ℕ))
          exact congrArg
            (fun p : Q => some (e (F.step p w[r]), fun _ : Fin m => (0 : ℕ)))
            (e.symm_apply_apply (F.run F.start (w.take r)))
        have hrun : F.run F.start (w.take (r+1)) =
            F.step (F.run F.start (w.take r)) w[r] := by
          calc
            _ = F.run (F.run F.start (w.take r)) [w[r]] := by
              rw [List.take_succ_eq_append_getElem hrlt]
              change F.machine.run F.start (w.take r ++ [w[r]]) =
                F.machine.run (F.machine.run F.start (w.take r)) [w[r]]
              exact F.machine.run_append _ _ _
            _ = _ := rfl
        let z : Fin G.states × (Fin m → ℕ) :=
          (e (F.run F.start (w.take r)), fun _ => 0)
        change M.trace w r = some (z, r) at hp
        change M.silent z = false at hs
        change M.advance z (some w[r]) =
          some (e (F.step (F.run F.start (w.take r)) w[r]), fun _ => 0) at ha
        rw [Control.trace, hp]
        change (if M.silent z then
          (M.advance z none).bind (fun c' => some (c', r))
          else (w[r]?).bind (fun b =>
            (M.advance z (some b)).bind (fun c' => some (c', r+1)))) = _
        rw [hs]
        change (w[r]?).bind (fun b =>
          (M.advance z (some b)).bind (fun c' => some (c', r+1))) = _
        rw [hw]
        change (M.advance z (some w[r])).bind (fun c' => some (c', r+1)) = _
        rw [hrun]
        exact congrArg
          (fun v : Option (Fin G.states × (Fin m → ℕ)) =>
            v.bind (fun c' => some (c', r+1))) ha
  have hsnap (r : ℕ) (hr : r ≤ w.length) :
      M.snapshot G.timing w r =
        some (e (F.run F.start (w.take r)),fun _ => 0) := by
    have ht := htrace r hr
    have hc : M.atSnapshot G.timing w r r := by
      refine ⟨_,ht,?_⟩
      intro _
      rfl
    have hex : ∃ t, M.atSnapshot G.timing w r t := ⟨r,hc⟩
    have hlo : r ≤ Nat.find hex := by
      obtain ⟨d,hd,_⟩ := Nat.find_spec hex
      exact Control.trace_read_le_time M w _ d r hd
    have hhi : Nat.find hex ≤ r := Nat.find_min' hex hc
    have heq : Nat.find hex = r := le_antisymm hhi hlo
    have htime : M.time G.timing w r = some r := by
      unfold Control.time
      rw [dif_pos hex,heq]
    rw [Control.snapshot, htime]
    change (M.trace w r).bind (fun cr => some cr.1) = _
    exact congrArg
      (fun v : Option ((Fin G.states × (Fin m → ℕ)) × ℕ) =>
        v.bind (fun cr => some cr.1)) ht
  have hd : M.Defined G.timing w := by
    intro r hr
    exact congrArg Option.isSome (hsnap r hr)
  have hmass : G.wordMass w =
      ∏ r : Fin w.length, (β (F.run F.start (w.take r.val)) (w.get r) : ℝ) := by
    change mass M G.timing (fun c => G.bet c.1 (signs c.2)) w = _
    unfold mass
    rw [if_pos hd]
    apply Finset.prod_congr rfl
    intro r _
    rw [hsnap r.val r.isLt.le]
    change (β (e.symm (e (F.run F.start (w.take r.val)))) (w.get r) : ℝ) = _
    rw [Equiv.symm_apply_apply]
  have hwager (p : Q) (a : Bit) : (β p a : ℝ) = F.wager p a := by
    have hpos : 0 < fairLaw.prob a := by
      change (0 : ℝ) < (2 : ℝ)⁻¹
      positivity
    unfold WeightedGambler.wager
    rw [hfactor,mul_comm (fairLaw.prob a),div_mul_cancel₀ _ hpos.ne']
  rw [hmass]
  unfold finiteMass
  rw [finiteMass_product]
  apply Finset.prod_congr rfl
  intro r _
  exact hwager _ _

/-- Every rational finite-state mass belongs to the bounded counter
class, for every number of counters, including zero. -/
theorem fsMasses_subset_counterMasses (m : ℕ) :
    fsMasses ⊆ counterMasses m true := by
  classical
  intro μ hμ
  rcases hμ with ⟨Q,hQ,F,hF,rfl⟩
  letI : Fintype Q := hQ
  have hfull : fairLaw.FullSupport := by
    intro a
    change (0 : ℝ) < (2 : ℝ)⁻¹
    positivity
  obtain ⟨β,hβ,hsum,hfactor⟩ := hF.exists_betting_distribution hfull
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let G : CounterGambler m := finiteWagerCounter (e F.start)
    (fun p a => e (F.step (e.symm p) a))
    (fun p a => β (e.symm p) a)
    (fun p a => hβ (e.symm p) a)
    (fun p => hsum (e.symm p))
  have hmem : G.wordMass ∈ counterMasses m true :=
    finiteWagerCounter_mass_mem (m:=m) (e F.start)
      (fun p a => e (F.step (e.symm p) a))
      (fun p a => β (e.symm p) a)
      (fun p a => hβ (e.symm p) a)
      (fun p => hsum (e.symm p))
  have heq : G.wordMass = finiteMass F := by
    funext w
    exact finiteWagerCounter_mass_eq_finiteMass (m:=m)
      F e β hβ hsum hfactor w
  rw [heq] at hmem
  exact hmem

/-- A finite-state gale expressed in the storage normalization. -/
private theorem storageGale_finiteMass {Q : Type}
    (F : WeightedGambler fairLaw Q) (s : ℝ) (w : Word) :
    gale (finiteMass F) s w = F.galeValue s F.start w := by
  symm
  have hmass : fairLaw.wordMass w = (2 : ℝ)^(-(w.length : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [fairLaw,LetterDistribution.uniform_wordMass,
      Real.rpow_natCast,Nat.cast_ofNat]
  unfold WeightedGambler.galeValue gale finiteMass
  rw [hmass,← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : -(w.length : ℝ)*(1-s) =
      s*(w.length : ℝ)+ -(w.length : ℝ) := by ring
  rw [hexp,Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  ring

/-- A successful nonnegative finite parameter bounds the real
dimension, even when the class has not yet been shown finite. -/
private theorem storageDimension_le_success
    (A : Set Mass) (x : Tape) (strong : Bool)
    (μ : Mass) (s : ℝ) (hμ : μ ∈ A) (hs : 0 ≤ s)
    (hwin : succeeds strong μ s x) :
    dimension strong A x ≤ s := by
  have hle : extendedDim strong A x ≤ ENNReal.ofReal s := by
    unfold extendedDim
    exact sInf_le ⟨s,μ,hμ,hs,hwin,rfl⟩
  calc
    dimension strong A x ≤ (ENNReal.ofReal s).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = s := ENNReal.toReal_ofReal hs

/-- Bounded-counter dimension is no larger than finite-state
dimension, for ordinary and strong success. -/
theorem counterDimension_le_fsDim (m : ℕ) (x : Tape) (strong : Bool) :
    dimension strong (counterMasses m true) x ≤ fsDim strong x := by
  have hfull : fairLaw.FullSupport := by
    intro a
    change (0 : ℝ) < (2 : ℝ)⁻¹
    positivity
  cases strong with
  | false =>
      change dimension false (counterMasses m true) x ≤
        sInf (finiteStateSuccessExponents fairLaw x)
      apply le_csInf (finiteStateSuccessExponents_nonempty
        (by decide : 2 ≤ 2) fairLaw hfull x)
      intro s hs
      obtain ⟨hs,Q,hQ,F,hF,hwin⟩ := hs
      have hmem : finiteMass F ∈ counterMasses m true :=
        fsMasses_subset_counterMasses m ⟨Q,hQ,F,hF,rfl⟩
      apply storageDimension_le_success _ x false (finiteMass F) s hmem hs
      change Multihead.Success (gale (finiteMass F) s) x
      intro B
      obtain ⟨n,_,hn⟩ := hwin B 0
      refine ⟨n,?_⟩
      rw [storageGale_finiteMass]
      exact hn.le
  | true =>
      change dimension true (counterMasses m true) x ≤
        sInf (finiteStateStrongSuccessExponents fairLaw x)
      apply le_csInf (finiteStateStrongSuccessExponents_nonempty
        (by decide : 2 ≤ 2) fairLaw hfull x)
      intro s hs
      obtain ⟨hs,Q,hQ,F,hF,hwin⟩ := hs
      have hmem : finiteMass F ∈ counterMasses m true :=
        fsMasses_subset_counterMasses m ⟨Q,hQ,F,hF,rfl⟩
      apply storageDimension_le_success _ x true (finiteMass F) s hmem hs
      change Tendsto (fun n : ℕ => gale (finiteMass F) s (prefixList x n))
        atTop atTop
      have heq : (fun n : ℕ => gale (finiteMass F) s (prefixList x n)) =
          (fun n : ℕ => F.galeValue s F.start (prefixList x n)) :=
        funext (fun n => storageGale_finiteMass F s (prefixList x n))
      rw [heq]
      exact hwin

/-- A bounded counter class has a finite successful exponent on
every tape, for both notions of success. -/
theorem counterExtendedDim_ne_top (m : ℕ) (x : Tape) (strong : Bool) :
    extendedDim strong (counterMasses m true) x ≠ ⊤ := by
  have hfull : fairLaw.FullSupport := by
    intro a
    change (0 : ℝ) < (2 : ℝ)⁻¹
    positivity
  obtain ⟨F,hF,hwin⟩ := exists_rational_gale_strongSuccess_above_one
    (by decide : 2 ≤ 2) fairLaw hfull (s:=2) (by norm_num)
  have hmem : finiteMass F ∈ counterMasses m true :=
    fsMasses_subset_counterMasses m ⟨Unit,inferInstance,F,hF,rfl⟩
  have hsuccess : succeeds strong (finiteMass F) 2 x := by
    cases strong with
    | false =>
        change Multihead.Success (gale (finiteMass F) 2) x
        intro B
        obtain ⟨n,_,hn⟩ := (hwin x).succeeds B 0
        exact ⟨n,by rw [storageGale_finiteMass]; exact hn.le⟩
    | true =>
        change Tendsto (fun n : ℕ => gale (finiteMass F) 2 (prefixList x n))
          atTop atTop
        have heq : (fun n : ℕ => gale (finiteMass F) 2 (prefixList x n)) =
            (fun n : ℕ => F.galeValue 2 F.start (prefixList x n)) :=
          funext (fun n => storageGale_finiteMass F 2 (prefixList x n))
        rw [heq]
        exact hwin x
  have hle : extendedDim strong (counterMasses m true) x ≤ ENNReal.ofReal 2 := by
    unfold extendedDim
    exact sInf_le ⟨2,finiteMass F,hmem,by norm_num,hsuccess,rfl⟩
  exact ne_of_lt (hle.trans_lt (by simp))

/-- An actual normal tape rules out every constant greater than one
in the bounded-counter comparison. -/
theorem counterBestConstant_le_one (m : ℕ) :
    bestConstant (counterMasses m true) ≤ 1 := by
  unfold bestConstant
  apply csSup_le
  · refine ⟨0,le_rfl,?_⟩
    intro x
    rw [zero_mul]
    exact ENNReal.toReal_nonneg
  · intro a ha
    obtain ⟨x,_,hx⟩ := exists_normal_fsDimension_one
    have h := ha.2 x
    rw [hx,mul_one] at h
    have hupper := counterDimension_le_fsDim m x false
    rw [hx] at hupper
    exact h.trans hupper

end
end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.finiteWagerCounter_mass_eq_finiteMass
#print axioms Agafonov.Algthermo.Storage.fsMasses_subset_counterMasses
#print axioms Agafonov.Algthermo.Storage.counterDimension_le_fsDim
#print axioms Agafonov.Algthermo.Storage.counterExtendedDim_ne_top
#print axioms Agafonov.Algthermo.Storage.counterBestConstant_le_one
