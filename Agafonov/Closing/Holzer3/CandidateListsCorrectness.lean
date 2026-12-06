module
public import Agafonov.Closing.Holzer3.CandidateLists
@[expose] public section

/-!
# Uniform disjunction of candidate verification streams

Holzer (2002), Theorem 8. The product of the candidate state and a
single latched Boolean evaluates the independently restarted candidate
blocks. A polynomial candidate list suffices, with genuine joint
uniformity and without selecting a surviving reference word.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section

variable {k q : ℕ}

/-- Every slot of candidate i decodes the corresponding individual
verification instruction. -/
theorem candidateList_instruction (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e n i u : ℕ)
    (hi : i < (n+2)^e) (hu : u < candidateDepth k q n) :
    cwStreamInstruction (candidateListStream M p e) n (candidateDepth k q n*i+u) =
      cwStreamInstruction (candidateSpec M (p i)) n u := by
  have hb := candidateDepth_pos M n
  have hd : (candidateDepth k q n*i+u)/candidateDepth k q n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hu, Nat.zero_add]
  have hm : (candidateDepth k q n*i+u)%candidateDepth k q n = u := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hl : candidateDepth k q n*i+u < (candidateListStream M p e).depth n := by
    change _ < (n+2)^e * candidateDepth k q n
    rw [Nat.mul_comm ((n+2)^e)]
    calc
      _ < candidateDepth k q n*i+candidateDepth k q n := Nat.add_lt_add_left hu _
      _ = candidateDepth k q n*(i+1) := by rw [Nat.mul_succ]
      _ ≤ _ := Nat.mul_le_mul_left _ hi
  have hc : u < (candidateSpec M (p i)).depth n := hu
  unfold cwStreamInstruction
  rw [ite_eq_left hl, ite_eq_left hc]
  simp [cwStreamDecodeDescriptor, candidateListStream, candidateSpec, hd, hm]
  rfl

/-- Folding a candidate block on the original input agrees with folding
its own verification stream on that input. -/
theorem candidateList_fold (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e : ℕ) {n : ℕ} (x : Fin n → Bool)
    (i : ℕ) (hi : i < (n+2)^e) :
    ∀ u, u ≤ candidateDepth k q n → ∀ s : Fin (refB k (q+1)),
      cwStreamFoldInterval (candidateListStream M p e) x (candidateDepth k q n*i) u s =
        cwStreamFoldInterval (candidateSpec M (p i)) x 0 u s := by
  intro u
  induction u with
  | zero =>
      intro _ s
      rfl
  | succ u ih =>
      intro hu s
      simp only [cwStreamFoldInterval, Nat.zero_add]
      exact congrArg₂ (cwStreamApply x)
        (candidateList_instruction M p e n i u hi (by omega)) (ih (by omega) s)

/-- A one-state commit table with no action on a true observation and
a stay action on a false observation. Its blocked flag accumulates
the disjunction of candidate outcomes. -/
def candidateOrMachine (e : ℕ) (he : 0 < e) : HolzerMachine Bool e 1 where
  start := 0
  final := {0}
  instruction := fun s v =>
    if v ⟨0,he⟩ = .letter true then ∅ else {(s,fun _ => .stay)}

/-- Membership of a reference state in the accepting set of a candidate
verification stream is decided by the membership test of that finite set. -/
instance candidateAccepting_decidable (M : HolzerMachine Bool k q)
    (p : Fin k → ℕ → ℕ → ℕ) (s : Fin (refB k (q+1))) :
    Decidable (s ∈ (candidateSpec M p).accepting) :=
  @Finset.decidableMem (Fin (candidateSpec M p).b) _ s (candidateSpec M p).accepting

/-- The independently restarted block supplies its candidate's verdict
in every view component. The outer commit table only uses this bit. -/
def candidateListObservation (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e : ℕ) : ActualObservationStream e where
  stream := candidateListStream M p e
  blockLength := candidateDepth k q
  decode := fun (s : Fin (refB k (q+1))) _ =>
    .letter (decide (s ∈ (candidateSpec M (p 0)).accepting))

/-- The number of candidate blocks is exactly the macro count of the
one-state disjunction table. -/
theorem candidateListObservation_fits (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e : ℕ) :
    ActualObservationFits (candidateListObservation M p e) 1 := by
  intro n
  change candidateDepth k q n * (1*(n+2)^e) ≤ (n+2)^e*candidateDepth k q n
  rw [Nat.one_mul, Nat.mul_comm]

/-- The compiler discharges the joint logspace indexing obligations for
the observation stream used by the disjunction. -/
theorem candidateListObservation_indexed (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (hi : CandidateListIndexed p) (e : ℕ) :
    ActualObservationIndexed (candidateListObservation M p e) := by
  refine ⟨candidateListStream_indexable M p hi e, ?_⟩
  exact lindexed_of_regComp (RegComp.mul (RegComp.const 1 (k+1))
    (RegComp.mul (RegComp.const 1 q)
      (RegComp.powc (RegComp.add (RegComp.coord 1 0) (RegComp.const 1 2)) k)))

/-- The compiled product is a uniform disjunction of the verification
streams, with a single absorbing acceptance flag. -/
def candidateDisjunctionSpec (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e : ℕ) (he : 0 < e) : CWStreamSpec :=
  observationProductSpec (candidateOrMachine e he) (candidateListObservation M p e)
    (candidateListObservation_fits M p e)

/-- The disjunction product is L-indexable. -/
theorem candidateDisjunctionSpec_indexable (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (hi : CandidateListIndexed p) (e : ℕ) (he : 0 < e) :
    CWStreamIndexable (candidateDisjunctionSpec M p e he) :=
  observationProductSpec_indexable (candidateOrMachine e he)
    (candidateListObservation M p e) (candidateListObservation_fits M p e)
    (candidateListObservation_indexed M p hi e)

/-- Each commit updates the old verdict by disjunction with the
current independently evaluated candidate's verdict. -/
theorem candidateOrCommit_flag (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e : ℕ) (he : 0 < e)
    (s : ObservationState 1 (refB k (q+1))) :
    (observationCommitMap (candidateOrMachine e he) (candidateListObservation M p e) s).1.2 =
      (s.1.2 || decide (s.2 ∈ (candidateSpec M (p 0)).accepting)) := by
  by_cases hb : s.1.2 = true
  · simp [observationCommitMap,hb]
  · have hf : s.1.2=false := by cases h : s.1.2 <;> simp_all
    by_cases ha : s.2 ∈ (candidateSpec M (p 0)).accepting
    · have hn : act0 (candidateOrMachine e he) s.1.1
          ((candidateListObservation M p e).decode s.2) = none := by
        unfold act0
        have hnone : ¬ ∃ a, HolzerEnabled (candidateOrMachine e he).instruction s.1.1
            ((candidateListObservation M p e).decode s.2) a := by
          rintro ⟨a,ha'⟩
          have hm := ha'.1
          change a ∈ (if (HolzerTapeSym.letter (decide (s.2 ∈
              (candidateSpec M (p 0)).accepting))) = .letter true then
                (∅ : Finset (HolzerAction e 1))
            else {(s.1.1,fun _ : Fin e => HolzerDir.stay)}) at hm
          rw [decide_eq_true ha] at hm
          change a ∈ (∅ : Finset (HolzerAction e 1)) at hm
          simp at hm
        rw [dite_eq_right hnone]
      simp [observationCommitMap,hf,hn,ha]
    · have hex : ∃ a, HolzerEnabled (candidateOrMachine e he).instruction s.1.1
          ((candidateListObservation M p e).decode s.2) a := by
        refine ⟨(s.1.1,fun _ => .stay), ?_, ?_⟩
        · change ((s.1.1,fun _ : Fin e => HolzerDir.stay) : HolzerAction e 1) ∈
              (if (HolzerTapeSym.letter (decide (s.2 ∈
                (candidateSpec M (p 0)).accepting))) = .letter true then
                (∅ : Finset (HolzerAction e 1))
              else {(s.1.1,fun _ : Fin e => HolzerDir.stay)})
          rw [decide_eq_false ha]
          change ((s.1.1,fun _ : Fin e => HolzerDir.stay) : HolzerAction e 1) ∈
            ({(s.1.1,fun _ : Fin e => HolzerDir.stay)} : Finset (HolzerAction e 1))
          exact Finset.mem_singleton_self _
        · intro j
          simp
      have hs : ∃ a, act0 (candidateOrMachine e he) s.1.1
          ((candidateListObservation M p e).decode s.2) = some a := by
        unfold act0
        rw [dite_eq_left hex]
        exact ⟨_,rfl⟩
      obtain ⟨a,hh⟩ := hs
      simp [observationCommitMap,hf,hh,ha]

/-- A commit resets the inner state regardless of the outcome. -/
theorem candidateOrCommit_reset (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e : ℕ) (he : 0 < e)
    (s : ObservationState 1 (refB k (q+1))) :
    (observationCommitMap (candidateOrMachine e he) (candidateListObservation M p e) s).2 =
      (candidateListStream M p e).start := rfl

/-- The state of the disjunction product after complete candidate
blocks. -/
def candidateDisjunctionState (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e : ℕ) (he : 0 < e)
    (w : List Bool) (t : ℕ) : ObservationState 1 (refB k (q+1)) :=
  (observationEquiv 1 (refB k (q+1))).symm
    (cwStreamFoldInterval (candidateDisjunctionSpec M p e he) (HolzerBPInput w) 0
      ((candidateDepth k q w.length+1)*t) (candidateDisjunctionSpec M p e he).start)

/-- At the end of each block, the disjunction flag has collected
exactly the candidates already evaluated, and the working state is
reset to the common candidate start. -/
theorem candidateDisjunction_invariant (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e : ℕ) (he : 0 < e) (w : List Bool) :
    ∀ t, t ≤ (w.length+2)^e →
      ((candidateDisjunctionState M p e he w t).1.2 = true ↔
        ∃ i<t, cwStreamAccepts (candidateSpec M (p i)) w) ∧
      (candidateDisjunctionState M p e he w t).2 = (candidateListStream M p e).start := by
  intro t
  induction t with
  | zero =>
      intro _
      have hstate : candidateDisjunctionState M p e he w 0 =
          (((candidateOrMachine e he).start,false),(candidateListStream M p e).start) := by
        simp only [candidateDisjunctionState,Nat.mul_zero,cwStreamFoldInterval,
          candidateDisjunctionSpec,observationProductSpec,candidateListObservation]
        exact (observationEquiv 1 (refB k (q+1))).symm_apply_apply _
      rw [hstate]
      exact ⟨by simp, rfl⟩
  | succ t ih =>
      intro ht
      obtain ⟨hflag,hstart⟩ := ih (by omega)
      let S := candidateListObservation M p e
      let O := candidateOrMachine e he
      let hf := candidateListObservation_fits M p e
      let P := candidateDisjunctionSpec M p e he
      let B := candidateDepth k q w.length
      have hlt : t < (w.length+2)^e := by omega
      have hsplit : cwStreamFoldInterval P (HolzerBPInput w) 0 ((B+1)*(t+1)) P.start =
          cwStreamFoldInterval P (HolzerBPInput w) ((B+1)*t) (B+1)
            (cwStreamFoldInterval P (HolzerBPInput w) 0 ((B+1)*t) P.start) := by
        rw [Nat.mul_succ, cwStreamFoldInterval_append, Nat.zero_add]
      have hmacro := observationMacro_fold O S hf (HolzerBPInput w) t
        (by simpa only [Nat.one_mul] using hlt)
        (cwStreamFoldInterval P (HolzerBPInput w) 0 ((B+1)*t) P.start)
      have hstep : candidateDisjunctionState M p e he w (t+1) =
          observationCommitMap O S
            ((candidateDisjunctionState M p e he w t).1,
              cwStreamFoldInterval (candidateListStream M p e) (HolzerBPInput w) (B*t) B
                (candidateDisjunctionState M p e he w t).2) := by
        unfold candidateDisjunctionState
        rw [hsplit]
        exact hmacro
      rw [hstep]
      refine ⟨?_, candidateOrCommit_reset M p e he _⟩
      have hfold : cwStreamFoldInterval (candidateListStream M p e) (HolzerBPInput w) (B*t) B
          (candidateDisjunctionState M p e he w t).2 =
          cwStreamFoldInterval (candidateSpec M (p t)) (HolzerBPInput w) 0 B
            (candidateListStream M p e).start :=
        (congrArg (cwStreamFoldInterval (candidateListStream M p e) (HolzerBPInput w) (B*t) B)
          hstart).trans (candidateList_fold M p e (HolzerBPInput w) t hlt B le_rfl _)
      have hacc : (cwStreamFoldInterval (candidateListStream M p e) (HolzerBPInput w) (B*t) B
          (candidateDisjunctionState M p e he w t).2 : Fin (refB k (q+1))) ∈
            (candidateSpec M (p 0)).accepting ↔
          cwStreamAccepts (candidateSpec M (p t)) w :=
        Iff.of_eq (congrArg (fun y : Fin (refB k (q+1)) =>
          y ∈ (candidateSpec M (p 0)).accepting) hfold)
      have hcommit := candidateOrCommit_flag M p e he
        ((candidateDisjunctionState M p e he w t).1,
          cwStreamFoldInterval (candidateListStream M p e) (HolzerBPInput w) (B*t) B
            (candidateDisjunctionState M p e he w t).2)
      refine ((Eq.to_iff (congrArg (· = true) hcommit)).trans
        (Bool.or_eq_true_iff.trans (or_congr Iff.rfl (decide_eq_true_iff.trans hacc)))).trans ?_
      change ((candidateDisjunctionState M p e he w t).1.2=true ∨
        cwStreamAccepts (candidateSpec M (p t)) w) ↔ _
      rw [hflag]
      constructor
      · rintro (⟨i,hi,h⟩ | h)
        · exact ⟨i,by omega,h⟩
        · exact ⟨t,Nat.lt_succ_self _,h⟩
      · rintro ⟨i,hi,h⟩
        by_cases hlt' : i<t
        · exact Or.inl ⟨i,hlt',h⟩
        · have heq : i=t := by omega
          subst i
          exact Or.inr h

/-- The compiled disjunction accepts exactly when at least one of the
polynomially many candidate streams accepts. -/
theorem candidateDisjunction_correct (M : HolzerMachine Bool k q)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (e : ℕ) (he : 0 < e) (w : List Bool) :
    cwStreamAccepts (candidateDisjunctionSpec M p e he) w ↔
      ∃ i < (w.length+2)^e, cwStreamAccepts (candidateSpec M (p i)) w := by
  have h := (candidateDisjunction_invariant M p e he w ((w.length+2)^e) le_rfl).1
  have hmem : ∀ σ, σ ∈ (candidateDisjunctionSpec M p e he).accepting ↔
      ((observationEquiv 1 (refB k (q+1))).symm σ).1.2=true ∧
      ((observationEquiv 1 (refB k (q+1))).symm σ).1.1 ∈
        (candidateOrMachine e he).final := by
    intro σ
    let τ : Fin (observationWidth 1 (refB k (q+1))) := σ
    have h' : τ ∈ (Finset.univ.filter (fun u : Fin (observationWidth 1 (refB k (q+1))) =>
        ((observationEquiv 1 (refB k (q+1))).symm u).1.2=true ∧
        ((observationEquiv 1 (refB k (q+1))).symm u).1.1 ∈
          (candidateOrMachine e he).final)) ↔
        ((observationEquiv 1 (refB k (q+1))).symm τ).1.2=true ∧
        ((observationEquiv 1 (refB k (q+1))).symm τ).1.1 ∈
          (candidateOrMachine e he).final := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h'
  change cwStreamFoldInterval (candidateDisjunctionSpec M p e he) (HolzerBPInput w) 0
    ((candidateDisjunctionSpec M p e he).depth w.length)
    (candidateDisjunctionSpec M p e he).start ∈
      (candidateDisjunctionSpec M p e he).accepting ↔ _
  rw [hmem]
  have hdep : (candidateDisjunctionSpec M p e he).depth w.length =
      (candidateDepth k q w.length+1)*(w.length+2)^e := by
    change (candidateDepth k q w.length+1)*(1*(w.length+2)^e) = _
    rw [Nat.one_mul]
  rw [hdep]
  change (candidateDisjunctionState M p e he w ((w.length+2)^e)).1.2=true ∧
      (candidateDisjunctionState M p e he w ((w.length+2)^e)).1.1 ∈
        (candidateOrMachine e he).final ↔ _
  have hstate : (candidateDisjunctionState M p e he w ((w.length+2)^e)).1.1 = (0:Fin 1) :=
    Subsingleton.elim _ _
  rw [hstate,h]
  simp [candidateOrMachine]

/-- A jointly indexed polynomial list covering each accepting run
suffices for L-uniform NC¹, with no assumption on rejecting runs
and no need to choose a correct candidate uniformly. -/
theorem candidateList_uniformNC (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (hi : CandidateListIndexed p)
    (e : ℕ) (he : 0 < e)
    (hc : CandidateListCovers M p (fun n => (n+2)^e)) :
    HolzerUniformLanguage M ∈ HolzerUniformNCClass := by
  rw [holzerUniformNC_eq_cwStream]
  refine ⟨candidateDisjunctionSpec M p e he,
    candidateDisjunctionSpec_indexable M p hi e he, ?_⟩
  intro w
  rw [candidateDisjunction_correct M p e he w]
  constructor
  · rintro ⟨T,c,h,hfin⟩
    obtain ⟨i,hi',hp⟩ := hc w T c h hfin
    exact ⟨i,hi',candidateSpec_complete_of_prefix M hd (p i) w T c h hfin hp⟩
  · rintro ⟨i,_,h⟩
    exact candidateSpec_sound M hd (p i) w h

/-- An ordinary K(n+1)^d list bound can be absorbed into one fixed
positive power of n+2. -/
theorem candidateList_bound_pow (K d : ℕ) :
    ∃ e : ℕ, 0 < e ∧ ∀ n, K*(n+1)^d ≤ (n+2)^e := by
  refine ⟨d+K+1, by omega, ?_⟩
  intro n
  have hK : K ≤ (n+2)^(K+1) := by
    induction K with
    | zero => omega
    | succ K ih =>
        rw [pow_succ]
        have hp : 0 < (n+2)^(K+1) := pow_pos (by omega) _
        have hmul : 2*(n+2)^(K+1) ≤ (n+2)^(K+1)*(n+2) := by
          rw [Nat.mul_comm 2]
          exact Nat.mul_le_mul_left _ (by omega)
        omega
  calc
    K*(n+1)^d ≤ (n+2)^(K+1)*(n+2)^d :=
      Nat.mul_le_mul hK (Nat.pow_le_pow_left (by omega) _)
    _ = (n+2)^(d+K+1) := by rw [← pow_add]; congr 1; omega

/-- The result applies to any fixed polynomial bound on candidate
number, with arbitrary total indexed candidates outside the bound. -/
theorem polynomialCandidateList_uniformNC (M : HolzerMachine Bool k q)
    (hd : HolzerDeterministic M.instruction)
    (p : ℕ → Fin k → ℕ → ℕ → ℕ) (hi : CandidateListIndexed p)
    (K d : ℕ) (hc : CandidateListCovers M p (fun n => K*(n+1)^d)) :
    HolzerUniformLanguage M ∈ HolzerUniformNCClass := by
  obtain ⟨e,he,hb⟩ := candidateList_bound_pow K d
  apply candidateList_uniformNC M hd p hi e he
  intro w T c h hfin
  obtain ⟨i,hi',hp⟩ := hc w T c h hfin
  exact ⟨i,lt_of_lt_of_le hi' (hb _),hp⟩

end

end Agafonov.Closing.Holzer3
