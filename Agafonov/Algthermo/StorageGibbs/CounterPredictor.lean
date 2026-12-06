module
public import Agafonov.Algthermo.StorageGibbs.CounterReads
public import Agafonov.Algthermo.StorageGibbs.RegisterDigitSearch
public import Agafonov.Algthermo.StorageGibbs.LatePrediction
@[expose] public section

/-!
# Two-counter prediction of computable tapes

Proposition 7.4 of the half-barrier paper. The input rank is an
ordinary virtual register, whose packed increment alone enforces
unbounded silent time while every individual digit computation terminates.
-/

namespace Agafonov.Algthermo.StorageGibbs

open Algthermo.Storage Holzer Relation

noncomputable section

private inductive DigitState (Q : Type)
  | tick | result | evaluate (q : Q) | read (b : Bit)
  deriving Fintype

private def digitContinue {Q : Type} : Option Q → DigitState Q
  | none => .result
  | some q => .evaluate q

private def digitInstructions {r : ℕ} (A : RegisterSegment r) (index out : Fin r) :
    DigitState A.Labels → RegisterInstruction r (DigitState A.Labels)
  | .tick => .increment index (.evaluate A.entry)
  | .result => .decrement out (.read 0) (.read 1)
  | .evaluate q => (A.code q).map digitContinue
  | .read b => .predict b .tick

private theorem instruction_map_nonpredict {r : ℕ} {Q S : Type}
    (f : Q → S) (I : RegisterInstruction r Q) (h : ∀ b q, I ≠ .predict b q) :
    ∀ b q, I.map f ≠ .predict b q := by
  cases I with
  | predict b q => exact (h b q rfl).elim
  | _ => simp [RegisterInstruction.map]

private theorem commandSegment_nonpredict {r : ℕ} (c : RMCmd r 0)
    (q : (commandSegment c).Labels) :
    ∀ b p, (commandSegment c).code q ≠ .predict b p := by
  induction c with
  | skip | inc | dec =>
      simp [commandSegment, singleRegisterInstruction]
  | seq a b ha hb =>
      rcases q with u | u
      · exact instruction_map_nonpredict _ _ (ha u)
      · exact instruction_map_nonpredict _ _ (hb u)
  | ifZ i a b ha hb =>
      rcases q with t | u | u
      · cases t <;> simp [commandSegment, RegisterSegment.ifZero]
      · exact instruction_map_nonpredict _ _ (ha u)
      · exact instruction_map_nonpredict _ _ (hb u)
  | whileNZ i a ih =>
      rcases q with t | u
      · cases t <;> simp [commandSegment, RegisterSegment.whileNonzero]
      · exact instruction_map_nonpredict _ _ (ih u)
  | slotInc i | slotDec i | slotClr i | slotFill i | ifSlot i | popLow i | pushTop1 i =>
      exact Fin.elim0 i

private theorem digitSegment_path {r : ℕ} (A : RegisterSegment r) (index out : Fin r)
    (hA : ∀ q b p, A.code q ≠ .predict b p)
    {u v : Option A.Labels × (Fin r → ℕ)} (h : ReflTransGen A.step u v) :
    ReflTransGen (virtualSilentStep (digitInstructions A index out))
      (digitContinue u.1,u.2) (digitContinue v.1,v.2) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
      obtain ⟨q,hq,hq'⟩ := hstep
      apply ih.tail
      rw [hq]
      refine ⟨instruction_map_nonpredict _ _ (hA q),?_⟩
      rw [digitContinue, digitInstructions, RegisterInstruction.execute_map,hq']

private def digitRegisters {r : ℕ} (index : Fin r) (n : ℕ) : Fin r → ℕ :=
  Function.update (fun _ => 0) index n

private theorem packedEncoding_rank {r : ℕ} (index : Fin r) (n : ℕ) :
    n < (twoCounterLayout r).enc (digitRegisters index n) := by
  let L := twoCounterLayout r
  change n < L.enc (digitRegisters index n)
  rw [L.enc_eq index]
  have hr : L.rest index (digitRegisters index n) = 1 := by
    unfold Holzer.RegLayout.rest
    apply Finset.prod_eq_one
    intro j hj
    simp [digitRegisters, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hr,mul_one]
  simpa only [digitRegisters,Function.update_self] using
    (show n < 2^n from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (L.hp index).two_le _)

private theorem runDigitProgram (x : Tape) (h : Computable (fun n => (x n).val)) :
    ∃ (r : ℕ) (index out : Fin r) (c : RMCmd r 0), index ≠ out ∧
      ∀ n, (commandSegment c).runs (digitRegisters index n)
        (Function.update (digitRegisters index n) out (x n).val) := by
  obtain ⟨k,hk⟩ := registerEvaluates_computableTape x h
  let r := k+2
  let index : Fin r := ⟨k,by omega⟩
  let out : Fin r := ⟨k+1,by omega⟩
  let work : Fin k ↪ Fin r := Fin.castLEEmb (by omega)
  have hio : index ≠ out := by
    intro h
    have he := congrArg Fin.val h
    dsimp [index,out] at he
    omega
  have hiw (j : Fin k) : index ≠ work j := by
    intro h
    have he := congrArg Fin.val h
    have hj := j.isLt
    change k = j.val at he
    omega
  have how (j : Fin k) : out ≠ work j := by
    intro h
    have he := congrArg Fin.val h
    have hj := j.isLt
    change k+1 = j.val at he
    omega
  obtain ⟨c,hc⟩ := hk r (fun _ => index) out work (fun _ => hio) (fun _ => hiw) how
  refine ⟨r,index,out,c,hio,fun n => ?_⟩
  obtain ⟨W,hW⟩ := hc (digitRegisters index n)
    (fun j => by simp [digitRegisters,Function.update_of_ne (hiw j).symm])
  have hrun := hW W le_rfl (fun i : Fin 0 => i.elim0)
  simpa [List.Vector.head_ofFn,digitRegisters] using commandSegment_runs hrun

/-- Every computable tape has a total two-counter predictor with
unbounded silent bursts and mass one on each of its prefixes. -/
theorem exists_twoCounterPredictor (x : Tape) (hx : Computable (fun n => (x n).val)) :
    ∃ G : CounterGambler 2, (∀ w, G.toCounterMachine.control.Defined G.timing w) ∧
      (¬ ∃ d, G.toCounterMachine.control.Bounded d) ∧ ∀ n, G.wordMass (prefixList x n) = 1 := by
  obtain ⟨r,index,out,c,hio,hRun⟩ := runDigitProgram x hx
  let A := commandSegment c
  let := A.finiteLabels
  let P := digitInstructions A index out
  let tickState : DigitState A.Labels := .tick
  let V := digitRegisters index
  let G := packedGambler (x 0) tickState P
  let M := G.toCounterMachine.control
  let cfg := packedBoundary (x 0) tickState P
  let stable (n : ℕ) := if n = 0 then M.initial else cfg (.read (x n)) (V n)
  have advanceDigit (n : ℕ) (w : Word) (t : ℕ)
      (h : M.trace w t = some (cfg tickState (V n),n+1)) :
      ∃ l, M.trace w (t+l) = some (cfg (.read (x (n+1))) (V (n+1)),n+1) := by
    let v := V (n+1)
    have he : Function.update (V n) index (V n index+1) = v := by
      simp [V,v,digitRegisters,Function.update_idem]
    obtain ⟨l,hl⟩ := (packedIncrement_trace (x 0) tickState P (q := tickState) (next := .evaluate A.entry)
      (i := index) rfl (V n) w t (n+1) h).1
    rw [he] at hl
    have path := digitSegment_path A index out (commandSegment_nonpredict c) (hRun (n+1))
    obtain ⟨m,hm⟩ := packedGambler_silentPath_trace (x 0) tickState P path w (t+l) (n+1) hl
    let v' := Function.update v out (x (n+1)).val
    obtain ⟨j,hj⟩ := packedSilentInstruction_trace (x 0) tickState P .result v'
      (by intro b q; simp [P,digitInstructions]) w (t+l+m) (n+1) hm
    have hV : v out = 0 := by simp [v,V,digitRegisters,Function.update_of_ne hio.symm]
    have hu : Function.update v out 0 = v := by rw [← hV, Function.update_eq_self]
    have he' : ((P .result).execute v') = (.read (x (n+1)),v) := by
      generalize hbit : x (n+1) = b
      fin_cases b <;> simp [P,digitInstructions,RegisterInstruction.execute,v',hbit,
        Function.update_idem, hu, hV]
    rw [he'] at hj
    exact ⟨l+m+j,by simpa only [Nat.add_assoc] using hj⟩
  have hStable (n : ℕ) : M.silent (stable n) = false := by
    by_cases hn : n = 0
    · simpa [stable,hn,M] using G.start_late (show G.timing = .late from rfl)
    · simpa only [stable,ite_eq_right hn] using
        packedGambler_predict_stable (x 0) tickState P
          (q := .read (x n)) (next := tickState) rfl (V n)
  have hTr (w : Word) (n : ℕ) (hn : n ≤ w.length) :
      ∃ t, M.trace w t = some (stable n,n) := by
    induction n with
    | zero => exact ⟨0,by simp [stable,Control.trace]⟩
    | succ n ih =>
        have hlt : n < w.length := by omega
        have he : w[n]? = some w[n] := List.getElem?_eq_getElem hlt
        by_cases hz : n = 0
        · subst n
          have haload := packedGambler_initial_read (x 0) tickState P w he
          have hInitialRegisters : V 0 = (fun _ => 0) := by
            simp [V,digitRegisters,Function.update_eq_self]
          rw [← hInitialRegisters] at haload
          obtain ⟨t,ht⟩ := advanceDigit 0 w 1 haload
          exact ⟨1+t,by simpa [stable] using ht⟩
        · obtain ⟨t,ht⟩ := ih hlt.le
          rw [show stable n = cfg (.read (x n)) (V n) by simp [stable,hz]] at ht
          have hs := packedGambler_predict_read (x 0) tickState P (q := .read (x n)) (next := tickState)
            rfl (V n) w he ht
          obtain ⟨l,hl⟩ := advanceDigit n w (t+1) hs
          exact ⟨t+1+l,by simpa [stable] using hl⟩
  refine ⟨G,defined_of_stable_traces stable hStable hTr,?_ ,?_⟩
  · rintro ⟨D,hD⟩
    let n := D+1
    let w := prefixList x (n+1)
    have hlen : n < w.length := by simp [w]
    obtain ⟨t,ht⟩ := hTr w n hlen.le
    have hn : n ≠ 0 := by simp [n]
    rw [show stable n = cfg (.read (x n)) (V n) by simp [stable,hn]] at ht
    have hread := packedGambler_predict_read (x 0) tickState P (q := .read (x n)) (next := tickState)
      rfl (V n) w (List.getElem?_eq_getElem hlen) ht
    obtain ⟨k,a,b,hk,ha,hb⟩ :=
      (packedIncrement_trace (x 0) tickState P (q := tickState) (next := .evaluate A.entry) (i := index)
        rfl (V n) w (t+1) (n+1) hread).2
    have hshort := hD w (t+1+1) k a b (n+1) ha hb
    have hlong := (packedEncoding_rank index n).trans_le hk
    dsimp [n] at hlong
    omega
  · change ∀ n, mass M .late (fun c => G.bet c.1 (signs c.2)) (prefixList x n) = 1
    apply mass_eq_one_of_stable_traces stable hStable hTr
    intro n
    by_cases hn : n = 0
    · subst n
      simp [stable,G,M,packedGambler,CounterMachine.control,packedWager,certainWager]
    · rw [show stable n = cfg (.read (x n)) (V n) by simp [stable,hn]]
      have hw := packedGambler_predict_wager (x 0) tickState P (q := .read (x n)) (next := tickState)
        rfl (V n)
      simpa [G,certainWager] using congrArg (fun W : Wager => W.weight (x n)) hw

end

end Agafonov.Algthermo.StorageGibbs

namespace Agafonov.Algthermo.Storage

open Algthermo.StorageGibbs

/-- Compiled two-counter predictors are perfect on computable tapes,
and their dimension on the computable normal tape is zero. -/
theorem twoCounterPrediction_holds : twoCounterPredictionStatement := by
  refine ⟨exists_twoCounterPredictor, counterBestConstant_of_perfect ?_⟩
  intro x hx
  obtain ⟨G,_,_,hG⟩ := exists_twoCounterPredictor x hx
  exact ⟨G,hG⟩

end Agafonov.Algthermo.Storage
