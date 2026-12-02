import Agafonov.Holzer.OneHeadBoundary
import Mathlib.Data.Fintype.EquivFin

/-!
# Synchronized scans of regular languages

Holzer (2002), Theorem 5(1), the regular-language inclusion.
A single head reads each ordinary cell exactly once, and the
computation blocks at the right marker. Its duration and positions
depend only on the input length.
-/

namespace Agafonov.Holzer

private noncomputable def scanCode (σ : Type) [Fintype σ] :
    σ ≃ Fin (Fintype.card σ) := Fintype.equivFin _

private noncomputable def scanInstruction {α σ : Type} [Fintype σ]
    (D : DFA α σ) : HolzerInstruction α 1 (Fintype.card σ) :=
  fun s v =>
    match v 0 with
    | .letter a => {((scanCode σ) (D.step ((scanCode σ).symm s) a),fun _ => .right)}
    | _ => ∅

private noncomputable def scanMachine {α σ : Type} [Fintype σ]
    (D : DFA α σ) : HolzerMachine α 1 (Fintype.card σ) where
  start := (scanCode σ) D.start
  final := by
    classical
    exact Finset.univ.filter (fun s => (scanCode σ).symm s ∈ D.accept)
  instruction := scanInstruction D

private theorem scan_enabled {α σ : Type} [Fintype σ]
    (D : DFA α σ) (s : Fin (Fintype.card σ)) (v : HolzerView α 1)
    (a : HolzerAction 1 (Fintype.card σ)) :
    HolzerEnabled (scanInstruction D) s v a ↔
      ∃ x, v 0 = .letter x ∧
        a = ((scanCode σ) (D.step ((scanCode σ).symm s) x),fun _ => .right) := by
  constructor
  · intro ha
    have hmem := ha.1
    unfold scanInstruction at hmem
    generalize hv : v 0 = sym at hmem ⊢
    cases sym with
    | left => exact (Finset.notMem_empty a hmem).elim
    | letter x => exact ⟨x,rfl,Finset.mem_singleton.mp hmem⟩
    | right => exact (Finset.notMem_empty a hmem).elim
  · rintro ⟨x,hv,rfl⟩
    refine ⟨?_,?_⟩
    · unfold scanInstruction
      rw [hv]
      exact Finset.mem_singleton_self _
    · intro i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      rw [hv]
      constructor <;> intro h <;> cases h

private theorem scan_det {α σ : Type} [Fintype σ] (D : DFA α σ) :
    HolzerDeterministic (scanMachine D).instruction := by
  intro s v a b ha hb
  obtain ⟨x,hx,rfl⟩ := (scan_enabled D s v a).mp ha
  obtain ⟨y,hy,rfl⟩ := (scan_enabled D s v b).mp hb
  have he : x = y := HolzerTapeSym.letter.inj (hx.symm.trans hy)
  subst y
  rfl

private theorem scan_oneWay {α σ : Type} [Fintype σ] (D : DFA α σ) :
    HolzerOneWay (scanMachine D).instruction := by
  intro s v a ha i
  obtain ⟨_,_,rfl⟩ := (scan_enabled D s v a).mp ha
  change HolzerDir.right ≠ HolzerDir.left
  intro h
  cases h

private abbrev ScanConfig (σ : Type) [Fintype σ] (n : ℕ) :=
  HolzerConfig 1 (Fintype.card σ) n

private noncomputable def scanAt {α σ : Type} [Fintype σ]
    (D : DFA α σ) (w : List α) (t : ℕ) (ht : t ≤ w.length) :
    ScanConfig σ w.length :=
  ⟨(scanCode σ) (D.eval (w.take t)),fun _ => ⟨t+1,by omega⟩⟩

private theorem scanAt_read {α σ : Type} [Fintype σ]
    (D : DFA α σ) (w : List α) (t : ℕ) (ht : t < w.length) :
    HolzerObserve w (scanAt D w t ht.le) 0 = .letter w[t] := by
  change HolzerRead w ⟨t+1,by omega⟩ = .letter w[t]
  have hne : t ≠ w.length := Nat.ne_of_lt ht
  simp [HolzerRead,hne]

private theorem scanAt_end {α σ : Type} [Fintype σ]
    (D : DFA α σ) (w : List α) :
    HolzerObserve w (scanAt D w w.length le_rfl) 0 = .right :=
  HolzerRead_right w

private theorem scanAt_step {α σ : Type} [Fintype σ]
    (D : DFA α σ) (w : List α) (t : ℕ) (ht : t < w.length) :
    HolzerStep (HolzerUniformExecution (scanMachine D)) w t
      (scanAt D w t ht.le) (scanAt D w (t+1) (by omega)) := by
  let c := scanAt D w t ht.le
  let a : HolzerAction 1 (Fintype.card σ) :=
    ((scanCode σ) (D.step ((scanCode σ).symm c.state) w[t]),fun _ => .right)
  have ha : HolzerEnabled (scanInstruction D) c.state (HolzerObserve w c) a :=
    (scan_enabled D c.state (HolzerObserve w c) a).mpr ⟨w[t],scanAt_read D w t ht,rfl⟩
  refine ⟨a,scanInstruction D,rfl,ha,?_,?_⟩
  · change (scanCode σ) (D.eval (w.take (t+1))) =
      (scanCode σ) (D.step ((scanCode σ).symm ((scanCode σ) (D.eval (w.take t)))) w[t])
    rw [(scanCode σ).symm_apply_apply, List.take_succ_eq_append_getElem ht,
      D.eval_append_singleton]
  · intro i
    change ((t + 1 + 1 : ℕ) : ℤ) = ((t + 1 : ℕ) : ℤ) + 1
    omega

private theorem scanAt_blocked {α σ : Type} [Fintype σ]
    (D : DFA α σ) (w : List α) :
    HolzerBlocked (HolzerUniformExecution (scanMachine D)) w w.length
      (scanAt D w w.length le_rfl) := by
  apply (holzerBlocked_iff_no_action _ (scanInstruction D) rfl).mpr
  rintro ⟨a,ha⟩
  obtain ⟨x,hx,_⟩ := (scan_enabled D _ _ a).mp ha
  rw [scanAt_end D w] at hx
  cases hx

private theorem scan_step_unique {α σ : Type} [Fintype σ]
    (D : DFA α σ) (w : List α) (t : ℕ) (c d e : ScanConfig σ w.length)
    (hd : HolzerStep (HolzerUniformExecution (scanMachine D)) w t c d)
    (he : HolzerStep (HolzerUniformExecution (scanMachine D)) w t c e) : d = e := by
  obtain ⟨a,δ,hδ,ha,hdstate,hdpos⟩ := hd
  obtain ⟨b,η,hη,hb,hestate,hepos⟩ := he
  change some (scanInstruction D) = some δ at hδ
  change some (scanInstruction D) = some η at hη
  have hδ' := Option.some.inj hδ
  have hη' := Option.some.inj hη
  subst δ
  subst η
  have hab := scan_det D c.state (HolzerObserve w c) a b ha hb
  subst b
  have hs : d.state = e.state := hdstate.trans hestate.symm
  have hp : d.pos = e.pos := by
    funext i
    apply Fin.ext
    have h := hdpos i
    have h' := hepos i
    exact Int.ofNat.inj (h.trans h'.symm)
  cases d with
  | mk ds dp =>
      cases e with
      | mk es ep =>
          change ds = es at hs
          change dp = ep at hp
          cases hs
          cases hp
          rfl

private theorem scanRun_at {α σ : Type} [Fintype σ]
    (D : DFA α σ) (w : List α) (t : ℕ) (ht : t ≤ w.length) :
    HolzerRun (HolzerUniformExecution (scanMachine D)) w t (scanAt D w t ht) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hlt : t < w.length := by omega
      exact ⟨scanAt D w t hlt.le,ih hlt.le,scanAt_step D w t hlt⟩

/-- The only possible real configurations are the successive
DFA scan configurations through the right marker. -/
private theorem scanRun_characterize {α σ : Type} [Fintype σ]
    (D : DFA α σ) (w : List α) (t : ℕ) (c : ScanConfig σ w.length)
    (hc : HolzerRun (HolzerUniformExecution (scanMachine D)) w t c) :
    ∃ ht : t ≤ w.length, c = scanAt D w t ht := by
  induction t generalizing c with
  | zero => exact ⟨Nat.zero_le _,hc⟩
  | succ t ih =>
      obtain ⟨d,hd,hs⟩ := hc
      obtain ⟨ht,rfl⟩ := ih d hd
      by_cases hlt : t < w.length
      · exact ⟨by omega,scan_step_unique D w t (scanAt D w t ht) c _
          hs (scanAt_step D w t hlt)⟩
      · have hEq : t = w.length := by omega
        subst t
        exact (scanAt_blocked D w c hs).elim

private theorem scan_U {α σ : Type} [Fintype σ] (D : DFA α σ) :
    HolzerU (HolzerUniformExecution (scanMachine D)) := by
  constructor
  · intro w v _hlen t c d hc hd
    obtain ⟨_,rfl⟩ := scanRun_characterize D w t c hc
    obtain ⟨_,rfl⟩ := scanRun_characterize D v t d hd
    rfl
  · intro n
    refine ⟨n,?_⟩
    intro w hw
    subst n
    refine ⟨⟨_,scanRun_at D w w.length le_rfl⟩,?_⟩
    intro t c hc
    obtain ⟨ht,rfl⟩ := scanRun_characterize D w t c hc
    refine ⟨ht,?_⟩
    constructor
    · intro hb
      by_cases hlt : t < w.length
      · exact (hb _ (scanAt_step D w t hlt)).elim
      · omega
    · intro he
      subst t
      exact scanAt_blocked D w

private theorem scan_accept_state {α σ : Type} [Fintype σ]
    (D : DFA α σ) (w : List α) :
    (scanAt D w w.length le_rfl).state ∈ (scanMachine D).final ↔ w ∈ D.accepts := by
  classical
  change (scanCode σ) (D.eval (w.take w.length)) ∈
    Finset.univ.filter (fun s => (scanCode σ).symm s ∈ D.accept) ↔ _
  rw [List.take_length]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,
    (scanCode σ).symm_apply_apply,DFA.mem_accepts]

private theorem scan_language {α σ : Type} [Fintype σ] (D : DFA α σ) :
    HolzerUniformLanguage (scanMachine D) = D.accepts := by
  apply Set.ext
  intro w
  change HolzerUniformAccepts (scanMachine D) w ↔ w ∈ D.accepts
  constructor
  · rintro ⟨t,c,hc,hf⟩
    obtain ⟨ht,rfl⟩ := scanRun_characterize D w t c hc.1
    have he : t = w.length := by
      by_cases hlt : t < w.length
      · exact (hc.2 _ (scanAt_step D w t hlt)).elim
      · omega
    subst t
    exact (scan_accept_state D w).mp hf
  · intro hw
    exact ⟨w.length,scanAt D w w.length le_rfl,
      ⟨scanRun_at D w w.length le_rfl,scanAt_blocked D w⟩,
      (scan_accept_state D w).mpr hw⟩

/-- Every regular language over a finite nonempty alphabet has a
one-head deterministic, one-way, synchronized recognizer. -/
theorem holzerRegular_subset_di (α : Type) (hf : Finite α) (hn : Nonempty α)
    (mode : HolzerTrajectory) (det oneWay : Bool) :
    HolzerRegularClass α ⊆ HolzerUniformDiClass α 1 det oneWay mode := by
  intro L hL
  change Language.IsRegular (show Language α from L) at hL
  obtain ⟨σ,hs,D,hD⟩ := hL
  letI : Fintype σ := hs
  have hu := scan_U D
  have hd : HolzerUniformDI mode (scanMachine D) := by
    cases mode with
    | definedTime => exact hu.1
    | full => exact HolzerU_implies_F hu
    | synchronized => exact hu
  exact ⟨hf,hn,by omega,Fintype.card σ,scanMachine D,fun _ => scan_det D,
    fun _ => scan_oneWay D,hd,(scan_language D).trans hD⟩

/-- The same witnesses give the ordinary uniform one-head inclusion. -/
theorem holzerRegular_subset_uniform (α : Type) (hf : Finite α) (hn : Nonempty α)
    (det oneWay : Bool) : HolzerRegularClass α ⊆ HolzerUniformClass α 1 det oneWay := by
  intro L hL
  obtain ⟨hf',hn',hk,q,M,hd,hw,_,hl⟩ :=
    holzerRegular_subset_di α hf hn .synchronized det oneWay hL
  exact ⟨hf',hn',hk,q,M,hd,hw,hl⟩

/-- Theorem 5(1): the ordinary and data-independent one-head
language classes are precisely the regular languages. -/
theorem HolzerTheoremFiveRegularStatement_holds : HolzerTheoremFiveRegularStatement := by
  intro α hfin hne
  letI : Fintype α := hfin
  have hf : Finite α := inferInstance
  constructor
  · intro det oneWay
    refine Set.Subset.antisymm ?_ (holzerRegular_subset_uniform α hf hne det oneWay)
    intro L hL
    obtain ⟨_,_,_,q,M,_,_,hl⟩ := hL
    change Language.IsRegular (show Language α from L)
    rw [← hl]
    exact holzer_oneHead_regular M
  · intro mode det oneWay
    refine Set.Subset.antisymm ?_ (holzerRegular_subset_di α hf hne mode det oneWay)
    intro L hL
    obtain ⟨_,_,_,q,M,_,_,_,hl⟩ := hL
    change Language.IsRegular (show Language α from L)
    rw [← hl]
    exact holzer_oneHead_regular M

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerRegular_subset_di
#print axioms Agafonov.Holzer.holzerRegular_subset_uniform
#print axioms Agafonov.Holzer.HolzerTheoremFiveRegularStatement_holds
