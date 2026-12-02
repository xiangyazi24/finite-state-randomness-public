import Agafonov.MultiheadLanguage.Theorem12Horizon
import Agafonov.MultiheadLanguage.Theorem12Orbit
import Agafonov.MultiheadLanguage.Theorem12Guards
import Agafonov.MultiheadLanguage.Theorem12Counters
import Agafonov.MultiheadLanguage.Theorem12Certificates
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring
/-!
# Phase execution for the three-head simulation
Ďuriš, Královič and Pardubská, JCSS 114 (2020), Theorem 12.
The guarded certificates describe physical addresses, whereas
the source automaton uses zero-based data indices. These lemmas
identify all the observations, execute the finite source control
over each certified interval, and prove the horizon decision.
The arithmetic subroutine contracts are used only at valid entries.
-/
namespace Agafonov.MultiheadLanguage
noncomputable section
variable {α : Type} {h q : ℕ}
/-- A real finite computation has a padded time witnessing its endpoint. -/
private theorem twelve_reach_padded (A : Machine α h q) (w : List α)
    {c : Config h q} (hr : Relation.ReflTransGen (Step false A w) (initial A) c) :
    ∃ t, PaddedReach false A w t c := by
  induction hr with
  | refl => exact ⟨0, rfl⟩
  | tail _ hs ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨t + 1, _, ht, Or.inl hs⟩
/-- Padding does not introduce any configuration unreachable by real steps. -/
private theorem twelve_padded_reach (A : Machine α h q) (w : List α)
    (t : ℕ) (c : Config h q) (hc : PaddedReach false A w t c) :
    Relation.ReflTransGen (Step false A w) (initial A) c := by
  induction t generalizing c with
  | zero =>
      change c = initial A at hc
      subst c
      exact Relation.ReflTransGen.refl
  | succ t ih =>
      obtain ⟨d, hd, hs | ⟨he, _⟩⟩ := hc
      · exact (ih d hd).tail hs
      · rw [he]
        exact ih d hd
/-- Acceptance is precisely the accepting state bit at the padded
horizon, including on the empty input and on nonterminating runs. -/
theorem twelve_accepts_horizon (A : Machine α h q) (hA : Deterministic A)
    (w : List α) :
    Accepts false A w ↔
      A.halt (twelvePaddedTrace A w (TwelveHorizon q h w.length)).state = some true := by
  constructor
  · rintro ⟨c, hc, ha⟩
    obtain ⟨t, ht⟩ := twelve_reach_padded A w hc
    have hd : ∀ d, ¬ Step false A w c d := by
      intro d hs
      have hn := hs.1
      rw [ha] at hn
      cases hn
    have hH := twelveHorizonStatement_holds α h q A hA w t c ht hd
    have he := twelvePaddedTrace_eq A hA w _ c hH
    rw [← he]
    exact ha
  · intro ha
    exact ⟨_, twelve_padded_reach A w _ _
      (twelvePaddedTrace_reaches A w _), ha⟩
/-- Under full data independence the canonical and actual padded
positions coincide, also after either computation has stopped. -/
theorem twelve_canonical_positions (A : Machine α h q)
    (hD : DataIndependent false A) (a : α) (w : List α) (t : ℕ) (i : Fin h) :
    (twelvePaddedTrace A w t).pos i =
      (twelvePaddedTrace A (List.replicate w.length a) t).pos i := by
  obtain ⟨f, hf⟩ := hD
  have hw := hf w t _ (twelvePaddedTrace_reaches A w t) i
  have hu := hf (List.replicate w.length a) t _
    (twelvePaddedTrace_reaches A (List.replicate w.length a) t) i
  rw [List.length_replicate] at hu
  exact hw.trans hu.symm
/-- The physical address predicted by a phase at its local time. -/
def twelvePhaseAddress (p : TwelvePhaseCode h q) (n t : ℕ) (i : Fin h) : ℕ :=
  (p.origin i).value n + twelveOrbitDisplacement p.table p.state t i
/-- Each phase address is exactly the actual source position plus one. -/
theorem twelve_phase_address (A : Machine α h q) (hA : Deterministic A)
    (hD : DataIndependent false A) (a : α) (w : List α)
    (p : TwelvePhaseCode h q) (hp : TwelvePhaseRealizes A a w.length p)
    (t : ℕ) (ht : t ≤ p.duration.value w.length) (i : Fin h) :
    twelvePhaseAddress p w.length t i =
      (twelvePaddedTrace A w (p.start.value w.length + t)).pos i + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, htrace⟩ := hp
  obtain ⟨c, hc, _, hpos⟩ := htrace t ht
  have he := twelvePaddedTrace_eq A hA (List.replicate w.length a) _ c hc
  have hi := hpos i
  rw [he] at hi
  exact hi.symm.trans (congrArg (fun x : ℕ => x + 1)
    (twelve_canonical_positions A hD a w (p.start.value w.length + t) i).symm)
/-- The canonical physical address stays inside the tape, including at
the endpoint of a phase. No positive velocity assumption is needed. -/
theorem twelve_phase_address_bound (A : Machine α h q) (a : α) (n : ℕ)
    (p : TwelvePhaseCode h q) (hp : TwelvePhaseRealizes A a n p)
    (t : ℕ) (ht : t ≤ p.duration.value n) (i : Fin h) :
    1 ≤ twelvePhaseAddress p n t i ∧ twelvePhaseAddress p n t i ≤ n + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, htrace⟩ := hp
  obtain ⟨c, hc, _, hpos⟩ := htrace t ht
  have bound (u : ℕ) (d : Config h q)
      (hd : PaddedReach false A (List.replicate n a) u d) :
      ∀ j, d.pos j ≤ n := by
    induction u generalizing d with
    | zero =>
        change d = initial A at hd
        subst d
        exact fun _ => Nat.zero_le _
    | succ u ih =>
        obtain ⟨e, he, hs | ⟨heq, _⟩⟩ := hd
        · obtain ⟨_, _, _, _, _, hb⟩ := hs
          rw [List.length_replicate] at hb
          exact hb
        · rw [heq]
          exact ih e he
  have hb := bound _ c hc
  change 1 ≤ (p.origin i).value n + twelveOrbitDisplacement p.table p.state t i ∧
    (p.origin i).value n + twelveOrbitDisplacement p.table p.state t i ≤ n + 1
  rw [← hpos i]
  exact ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ (hb i)⟩
/-- Recover a source letter from a symbol read at a physical coordinate. -/
def twelveReadSymbol : TwoWaySymbol α → Option α
  | .left => none
  | .data a => some a
  | .right => none
theorem twelve_read_symbol_succ (w : List α) (i : ℕ) :
    twelveReadSymbol (twoWayLetter w (i + 1)) = w[i]? := by
  change twelveReadSymbol (match w[i]? with
    | none => TwoWaySymbol.right
    | some a => TwoWaySymbol.data a) = w[i]?
  cases w[i]? <;> rfl
/-- The view assembled by fetching the prescribed addresses in order. -/
def twelvePhaseView (w : List α) (p : TwelvePhaseCode h q) (t : ℕ) : View α h :=
  ⟨fun i => twelveReadSymbol (twoWayLetter w (twelvePhaseAddress p w.length t i)),
    fun _ _ => false⟩
theorem twelve_phase_view_eq (A : Machine α h q) (hA : Deterministic A)
    (hD : DataIndependent false A) (a : α) (w : List α)
    (p : TwelvePhaseCode h q) (hp : TwelvePhaseRealizes A a w.length p)
    (t : ℕ) (ht : t ≤ p.duration.value w.length) :
    twelvePhaseView w p t =
      observe false w (twelvePaddedTrace A w (p.start.value w.length + t)) := by
  have he : (fun i => twelveReadSymbol
      (twoWayLetter w (twelvePhaseAddress p w.length t i))) =
        (fun i : Fin h => w[(twelvePaddedTrace A w (p.start.value w.length + t)).pos i]?) := by
    funext i
    rw [twelve_phase_address A hA hD a w p hp t ht i, twelve_read_symbol_succ]
  unfold twelvePhaseView observe
  rw [he]
  simp
/-- The source control uses only the finite view: absent letters
indicate the right marker and disallow advancing that head. -/
def TwelveSourceEnabled (A : Machine α h q) (s : Fin q) (v : View α h)
    (z : Action q h) : Prop :=
  A.halt s = none ∧ z ∈ A.delta s v ∧
    ∀ i, v.letters i = none → z.2 i = false
/-- The padded source-state update can be implemented in finite
control, without storing a source head coordinate or the time. -/
def twelveSourceTick (A : Machine α h q) (s : Fin q) (v : View α h) : Fin q := by
  classical
  exact if hz : ∃ z, TwelveSourceEnabled A s v z then (Classical.choose hz).1 else s
private theorem twelve_enabled_of_step (A : Machine α h q) (w : List α)
    {c d : Config h q} (hs : Step false A w c d) :
    ∃ z, TwelveSourceEnabled A c.state (observe false w c) z ∧ d.state = z.1 := by
  obtain ⟨hh, z, hz, hd, hm, hb⟩ := hs
  refine ⟨z, ⟨hh, hz, ?_⟩, hd⟩
  intro i hi
  change w[c.pos i]? = none at hi
  have hlo := List.getElem?_eq_none_iff.mp hi
  have hmove := hm i
  have hbound := hb i
  cases he : z.2 i with
  | false => rfl
  | true =>
      rw [he] at hmove
      change d.pos i = c.pos i + 1 at hmove
      omega
private theorem twelve_step_of_enabled (A : Machine α h q) (w : List α)
    (c : Config h q) (hc : ∀ i, c.pos i ≤ w.length)
    (z : Action q h) (hz : TwelveSourceEnabled A c.state (observe false w c) z) :
    Step false A w c ⟨z.1, fun i => c.pos i + (z.2 i).toNat⟩ := by
  refine ⟨hz.1, z, hz.2.1, rfl, fun _ => rfl, ?_⟩
  intro i
  change c.pos i + (z.2 i).toNat ≤ w.length
  by_cases hi : c.pos i < w.length
  · cases z.2 i with
    | false => exact hc i
    | true =>
        change c.pos i + 1 ≤ w.length
        omega
  · have hn : (observe false w c).letters i = none :=
      List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hi)
    simpa [hz.2.2 i hn] using hc i
/-- One finite control update equals the actual next padded state.
The deadlock branch preserves the state, including rejecting
deadlocks whose halt flag is none. -/
theorem twelve_source_tick_trace (A : Machine α h q) (hA : Deterministic A)
    (w : List α) (t : ℕ) :
    twelveSourceTick A (twelvePaddedTrace A w t).state
      (observe false w (twelvePaddedTrace A w t)) =
      (twelvePaddedTrace A w (t + 1)).state := by
  classical
  rcases twelvePaddedTrace_succ_cases A w t with hs | ⟨he, hdead⟩
  · obtain ⟨z, hz, hstate⟩ := twelve_enabled_of_step A w hs
    have hex : ∃ z, TwelveSourceEnabled A (twelvePaddedTrace A w t).state
        (observe false w (twelvePaddedTrace A w t)) z := ⟨z, hz⟩
    rw [twelveSourceTick, dif_pos hex]
    have hchosen := Classical.choose_spec hex
    have heq := hA _ _ _ _ hchosen.2.1 hz.2.1
    rw [heq]
    exact hstate.symm
  · have hn : ¬ ∃ z, TwelveSourceEnabled A (twelvePaddedTrace A w t).state
        (observe false w (twelvePaddedTrace A w t)) z := by
      rintro ⟨z, hz⟩
      exact hdead _ (twelve_step_of_enabled A w _ (twelvePaddedTrace_pos_le A w t) z hz)
    rw [twelveSourceTick, dif_neg hn, he]
/-- Execute the abstract finite source-control updates of one phase.
This recursion specifies the effect of the physical phase loop;
it is not itself a finite automaton with a length oracle. -/
def twelvePhaseRun (A : Machine α h q) (w : List α)
    (p : TwelvePhaseCode h q) (s : Fin q) : ℕ → Fin q
  | 0 => s
  | t + 1 => twelveSourceTick A (twelvePhaseRun A w p s t) (twelvePhaseView w p t)
theorem twelve_phase_run_correct (A : Machine α h q) (hA : Deterministic A)
    (hD : DataIndependent false A) (a : α) (w : List α)
    (p : TwelvePhaseCode h q) (hp : TwelvePhaseRealizes A a w.length p)
    (s : Fin q) (hs : s = (twelvePaddedTrace A w (p.start.value w.length)).state)
    (t : ℕ) (ht : t ≤ p.duration.value w.length) :
    twelvePhaseRun A w p s t =
      (twelvePaddedTrace A w (p.start.value w.length + t)).state := by
  induction t with
  | zero => exact hs
  | succ t ih =>
      change twelveSourceTick A (twelvePhaseRun A w p s t) (twelvePhaseView w p t) =
        (twelvePaddedTrace A w (p.start.value w.length + (t + 1))).state
      rw [ih (by omega), twelve_phase_view_eq A hA hD a w p hp t (by omega), Nat.add_succ]
      exact twelve_source_tick_trace A hA w _
/-- Execute each phase for its certified duration, passing the source
state unchanged across the phase boundary. -/
def twelveRunPhases (A : Machine α h q) (w : List α) :
    List (TwelvePhaseCode h q) → Fin q → Fin q
  | [], s => s
  | p :: ps, s => twelveRunPhases A w ps
      (twelvePhaseRun A w p s (p.duration.value w.length))
/-- Consecutive certified intervals compose to the source state
at the end of the entire partition, including an empty suffix. -/
theorem twelve_run_phases_correct (A : Machine α h q) (hA : Deterministic A)
    (hD : DataIndependent false A) (a : α) (w : List α)
    (ps : List (TwelvePhaseCode h q)) (H S : ℕ)
    (hpart : TwelvePartition H S (ps.map (fun p => p.interval w.length)))
    (hreal : ∀ p ∈ ps, TwelvePhaseRealizes A a w.length p)
    (s : Fin q) (hs : s = (twelvePaddedTrace A w S).state) :
    twelveRunPhases A w ps s = (twelvePaddedTrace A w H).state := by
  induction ps generalizing S s with
  | nil =>
      change S = H at hpart
      rw [hpart] at hs
      exact hs
  | cons p ps ih =>
      change p.start.value w.length = S ∧ 0 < p.duration.value w.length ∧
        S + p.duration.value w.length ≤ H ∧
        TwelvePartition H (S + p.duration.value w.length)
          (ps.map (fun r => r.interval w.length)) at hpart
      have hp := hreal p List.mem_cons_self
      have hs' : s = (twelvePaddedTrace A w (p.start.value w.length)).state := by
        rw [hpart.1]
        exact hs
      have hrun := twelve_phase_run_correct A hA hD a w p hp s hs'
        (p.duration.value w.length) le_rfl
      rw [hpart.1] at hrun
      change twelveRunPhases A w ps
        (twelvePhaseRun A w p s (p.duration.value w.length)) = _
      exact ih (S + p.duration.value w.length) hpart.2.2.2
        (fun r hr => hreal r (List.mem_cons_of_mem p hr)) _ hrun
/-- Running a valid descriptor gives the exact horizon decision. -/
theorem twelve_descriptor_decision (A : Machine α h q) (hA : Deterministic A)
    (hD : DataIndependent false A) (a : α) (w : List α)
    (D : TwelveDescriptor h q) (hV : D.valid A a w.length) :
    (A.halt (twelveRunPhases A w D.phases A.start) = some true) ↔ Accepts false A w := by
  have he := twelve_run_phases_correct A hA hD a w D.phases
    (TwelveHorizon q h w.length) 0 hV.2.1 hV.2.2 A.start rfl
  rw [he]
  exact (twelve_accepts_horizon A hA w).symm
/-- A guard selector has only finite states and a finite descriptor
index as output. No evaluated affine coefficient is stored. -/
structure TwelveGuardSelector (D : List (TwelveDescriptor h q)) where
  control : TwelveUnaryControl
  select : Fin control.size → Option (Fin D.length)
/-- A product of the proved unary guard controls selects some
satisfied guard whenever at least one exists. -/
theorem twelve_guard_selector (D : List (TwelveDescriptor h q)) :
    ∃ G : TwelveGuardSelector D, ∀ n,
      (∀ i, G.select (G.control.state n) = some i → (D[i.val]'i.isLt).guard.holds n) ∧
      ((∃ i : Fin D.length, (D[i.val]'i.isLt).guard.holds n) →
        ∃ i, G.select (G.control.state n) = some i) := by
  classical
  let U (i : Fin D.length) : TwelveUnaryControl :=
    Classical.choose (twelveUnaryGuardStatement_holds (D[i.val]'i.isLt).guard)
  have hU (i : Fin D.length) (n : ℕ) :
      (U i).test ((U i).state n) = true ↔ (D[i.val]'i.isLt).guard.holds n :=
    Classical.choose_spec (twelveUnaryGuardStatement_holds (D[i.val]'i.isLt).guard) n
  let S := (i : Fin D.length) → Fin (U i).size
  letI : Fintype S := inferInstanceAs (Fintype ((i : Fin D.length) → Fin (U i).size))
  let s : S := fun i => (U i).start
  let tick : S → S := fun x i => (U i).tick (x i)
  let f : ℕ → S := fun n i => (U i).state n
  let test : S → Bool := fun _ => false
  let C := twelveUnaryEncode s tick test
  let pick (x : S) : Option (Fin D.length) :=
    if he : ∃ i, (U i).test (x i) = true then some (Classical.choose he) else none
  refine ⟨⟨C, fun j => pick ((Fintype.equivFin S).symm j)⟩, ?_⟩
  intro n
  have he : C.state n = Fintype.equivFin S (f n) :=
    twelveUnaryEncode_state s tick test f rfl (fun _ => rfl) n
  change (∀ i, pick ((Fintype.equivFin S).symm (C.state n)) = some i →
      (D[i.val]'i.isLt).guard.holds n) ∧
    ((∃ i : Fin D.length, (D[i.val]'i.isLt).guard.holds n) →
      ∃ i, pick ((Fintype.equivFin S).symm (C.state n)) = some i)
  rw [he, Equiv.symm_apply_apply]
  constructor
  · intro i hi
    by_cases hb : ∃ j, (U j).test (f n j) = true
    · change (if e : ∃ j, (U j).test (f n j) = true
        then some (Classical.choose e) else none) = some i at hi
      rw [dif_pos hb] at hi
      have ht := Classical.choose_spec hb
      rw [Option.some.inj hi] at ht
      exact (hU i n).mp ht
    · change (if e : ∃ j, (U j).test (f n j) = true
        then some (Classical.choose e) else none) = some i at hi
      rw [dif_neg hb] at hi
      cases hi
  · rintro ⟨i, hi⟩
    have hb : ∃ j, (U j).test (f n j) = true := ⟨i, (hU i n).mpr hi⟩
    refine ⟨Classical.choose hb, ?_⟩
    change (if e : ∃ j, (U j).test (f n j) = true
        then some (Classical.choose e) else none) = _
    rw [dif_pos hb]
/-- For a complete certificate family every positive length receives
a selected descriptor, and every returned descriptor is valid. -/
theorem twelve_select_valid (A : Machine α h q) (a : α)
    (D : List (TwelveDescriptor h q)) (hD : TwelveCertificateFamily A a D) :
    ∃ G : TwelveGuardSelector D, ∀ n, 1 ≤ n →
      ∃ i : Fin D.length, G.select (G.control.state n) = some i ∧
        (D[i.val]'i.isLt).valid A a n := by
  obtain ⟨G, hG⟩ := twelve_guard_selector D
  refine ⟨G, ?_⟩
  intro n hn
  obtain ⟨d, hd, hg⟩ := hD.1 n hn
  obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hd
  have hex : ∃ i : Fin D.length, (D[i.val]'i.isLt).guard.holds n := by
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [hje]
    exact hg
  obtain ⟨i, hi⟩ := (hG n).2 hex
  exact ⟨i, hi, hD.2 _ (List.getElem_mem i.isLt) n hn ((hG n).1 i hi)⟩
/-- The same finite affine probe routine can be used at every local
time of every length admitted by this symbolic phase. -/
theorem twelve_phase_probe_call (hE : twelveAffineEmitterStatement)
    (A : Machine α h q) (a : α) (p : TwelvePhaseCode h q) (i : Fin h) :
    ∃ (s : ℕ) (B : TwoWayMachine Unit 2 s),
      TwelveProbeCorrect B (p.origin i) ∧
      ∀ n, TwelvePhaseRealizes A a n p → ∀ t ≤ p.duration.value n,
        ∃ c, TwelveRoutineHalts B n
          ⟨B.start, fun j => if j = 0 then 0 else
            twelveOrbitDisplacement p.table p.state t i⟩ c ∧
          c.pos 0 = 0 ∧ c.pos 1 = twelvePhaseAddress p n t i := by
  obtain ⟨s, B, hB⟩ := (hE (p.origin i)).1
  refine ⟨s, B, hB, ?_⟩
  intro n hp t ht
  have hb := (twelve_phase_address_bound A a n p hp t ht i).2
  have horigin : (p.origin i).exactAt n ((p.origin i).value n) := hp.2.2.2.2.2.1 i
  have hroom : twelveOrbitDisplacement p.table p.state t i + (p.origin i).value n ≤ n + 1 := by
    change (p.origin i).value n + twelveOrbitDisplacement p.table p.state t i ≤ n + 1 at hb
    rw [Nat.add_comm (twelveOrbitDisplacement p.table p.state t i) ((p.origin i).value n)]
    exact hb
  obtain ⟨c, hc, hs, hpos⟩ := hB.2 n _ _ horigin hroom
  exact ⟨c, hc, hs, hpos.trans (Nat.add_comm _ _)⟩
/-- A fixed high-digit bound suffices for the horizon, and hence
for the magnitude of a time-minus-duration comparison. -/
theorem twelve_horizon_capacity (q h n : ℕ) :
    TwelveHorizon q h n ≤ (q * (h + 1) + 1) * (n + 2) + n + 1 := by
  have hm : h * (n + 1) ≤ h * (n + 2) :=
    Nat.mul_le_mul_left h (by omega)
  have hb : h * (n + 1) + 1 ≤ (h + 1) * (n + 2) := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hq := Nat.mul_le_mul_left q hb
  unfold TwelveHorizon
  have he : (q * (h + 1) + 1) * (n + 2) = q * ((h + 1) * (n + 2)) + (n + 2) := by ring
  rw [he]
  omega
/-! ### Comparing an encoded counter with a certified phase duration -/
private theorem twelve_call_pos_bound {j s n : ℕ} (B : TwoWayMachine Unit j s)
    {c d : Config j s} (hc : ∀ i, c.pos i ≤ n + 1)
    (hr : TwelveRoutineHalts B n c d) : ∀ i, d.pos i ≤ n + 1 := by
  have hreach := hr.1
  cases hreach with
  | refl => exact hc
  | tail _ hs =>
      obtain ⟨_, _, _, _, _, hb⟩ := hs
      rw [List.length_replicate] at hb
      exact hb
/-- Two affine calls test equality of a nonnegative local time and
the phase duration, and restore the integer represented by the time
counter. The comparison bit is read from the first exit state. -/
theorem twelve_compare_calls {B : ℕ} (P : TwelveCounterProgram B 1)
    (E : TwelveAffine) (hP : TwelveCounterCorrect P E) (n L t : ℕ)
    (hE : E.exactAt n L) (ht : t ≤ L) (hL : L ≤ B * (n + 2) + n + 1)
    (high : Fin (B + 1)) (neg : Bool) (p : ℕ) (hp : p ≤ n + 1)
    (hv : twelveCounterValue n high.val p neg = (t : ℤ)) :
    ∃ c d,
      TwelveRoutineHalts P.machine n
        ⟨P.entry false high neg, fun i => if i = 0 then p else 0⟩ c ∧
      (P.zeroTest c.state = true ↔ t = L) ∧
      (∀ i, i ≠ 0 → c.pos i = 0) ∧
      TwelveRoutineHalts P.machine n
        ⟨P.entry true (P.high c.state) (P.negative c.state),
          fun i => if i = 0 then c.pos 0 else 0⟩ d ∧
      twelveCounterValue n (P.high d.state).val (d.pos 0) (P.negative d.state) = (t : ℤ) ∧
      (∀ i, i ≠ 0 → d.pos i = 0) := by
  have hdiff : (t : ℤ) - (L : ℤ) = -((L - t : ℕ) : ℤ) := by omega
  have hsmall : ((t : ℤ) - (L : ℤ)).natAbs ≤ B * (n + 2) + n + 1 := by
    rw [hdiff, Int.natAbs_neg, Int.natAbs_natCast]
    exact (Nat.sub_le L t).trans hL
  have hcall := hP.2 n L hE high neg false p hp
  rw [hv] at hcall
  obtain ⟨c, hc, hcv, hcz, hcs⟩ := hcall hsmall
  change twelveCounterValue n (P.high c.state).val (c.pos 0) (P.negative c.state) =
    (t : ℤ) - (L : ℤ) at hcv
  change (P.zeroTest c.state = true ↔ (t : ℤ) - (L : ℤ) = 0) at hcz
  have hbound : ∀ i : Fin 2, (if i = 0 then p else 0) ≤ n + 1 := by
    intro i
    split
    · exact hp
    · exact Nat.zero_le _
  have hcp : c.pos 0 ≤ n + 1 := twelve_call_pos_bound P.machine hbound hc 0
  have htcap : ((t : ℤ)).natAbs ≤ B * (n + 2) + n + 1 := by
    rw [Int.natAbs_natCast]
    exact ht.trans hL
  have hcall' := hP.2 n L hE (P.high c.state) (P.negative c.state) true (c.pos 0) hcp
  rw [hcv] at hcall'
  have hrestore : (((t : ℤ) - (L : ℤ)) + (L : ℤ)).natAbs ≤ B * (n + 2) + n + 1 := by
    rw [sub_add_cancel]
    exact htcap
  obtain ⟨d, hd, hdv, _, hds⟩ := hcall' hrestore
  change twelveCounterValue n (P.high d.state).val (d.pos 0) (P.negative d.state) =
    (t : ℤ) - (L : ℤ) + (L : ℤ) at hdv
  rw [sub_add_cancel] at hdv
  exact ⟨c, d, hc, hcz.trans (by omega), hcs, hd, hdv, hds⟩
/-! ### The finite data registers and the ordered symbol-read events -/
/-- A physical controller labels each microstep by a finite instruction.
A symbol fetch reads the probe head; an advance updates the source
state once. All administrative transitions have the idle label. -/
inductive TwelveMotionInstruction (h : ℕ)
  | idle
  | fetch (i : Fin h)
  | advance
/-- The data part of a motion instruction, after the actual probe read. -/
inductive TwelveReadEvent (α : Type) (h : ℕ)
  | idle
  | fetch (i : Fin h) (v : TwoWaySymbol α)
  | advance
def twelveObservedEvent (i : TwelveMotionInstruction h)
    (v : TwoWayView α 3) : TwelveReadEvent α h :=
  match i with
  | .idle => .idle
  | .fetch j => .fetch j (v.letters 2)
  | .advance => .advance
abbrev TwelveRegisters (α : Type) (h q : ℕ) := Fin q × (Fin h → Option α)
/-- The payload update is a finite table when the alphabet is finite.
Only the probe symbol is used in a fetch; motion and termination
remain separate from this payload. -/
def twelveEventUpdate (A : Machine α h q) (r : TwelveRegisters α h q) :
    TwelveReadEvent α h → TwelveRegisters α h q
  | .idle => r
  | .fetch i v => (r.1, fun j => if j = i then twelveReadSymbol v else r.2 j)
  | .advance => (twelveSourceTick A r.1 ⟨r.2, fun _ _ => false⟩, r.2)
private theorem twelve_fetch_fold (A : Machine α h q)
    (letters : Fin h → TwoWaySymbol α) (is : List (Fin h))
    (r : TwelveRegisters α h q) :
    let out := (is.map (fun i => TwelveReadEvent.fetch i (letters i))).foldl
      (twelveEventUpdate A) r
    out.1 = r.1 ∧ ∀ j, out.2 j =
      if j ∈ is then twelveReadSymbol (letters j) else r.2 j := by
  induction is generalizing r with
  | nil => simp
  | cons i is ih =>
      let r' := twelveEventUpdate A r (.fetch i (letters i))
      change ((is.map (fun j => TwelveReadEvent.fetch j (letters j))).foldl
        (twelveEventUpdate A) r').1 = r.1 ∧
        ∀ j, ((is.map (fun j => TwelveReadEvent.fetch j (letters j))).foldl
          (twelveEventUpdate A) r').2 j =
          if j ∈ i :: is then twelveReadSymbol (letters j) else r.2 j
      have ht := ih r'
      refine ⟨ht.1.trans rfl, ?_⟩
      intro j
      rw [ht.2 j]
      by_cases hj : j ∈ is
      · simp [hj]
      · by_cases he : j = i
        · subst j
          simp [hj, r', twelveEventUpdate]
        · simp [hj, he, r', twelveEventUpdate]
/-- One iteration fetches all simulated head symbols, in their
finite index order, then performs the source-state update. -/
def twelveStepEvents (w : List α) (p : TwelvePhaseCode h q)
    (t : ℕ) : List (TwelveReadEvent α h) :=
  (List.ofFn (fun i : Fin h => TwelveReadEvent.fetch i
    (twoWayLetter w (twelvePhaseAddress p w.length t i)))) ++ [.advance]
/-- Replacing the direct view lookup by the finite sequence of symbol
fetches gives exactly the same source-state update. -/
theorem twelve_step_events_effect (A : Machine α h q) (w : List α)
    (p : TwelvePhaseCode h q) (t : ℕ) (r : TwelveRegisters α h q) :
    ((twelveStepEvents w p t).foldl (twelveEventUpdate A) r).1 =
      twelveSourceTick A r.1 (twelvePhaseView w p t) := by
  let letters : Fin h → TwoWaySymbol α :=
    fun i => twoWayLetter w (twelvePhaseAddress p w.length t i)
  let is : List (Fin h) := List.ofFn id
  let xs := is.map (fun i => TwelveReadEvent.fetch i (letters i))
  let r' := xs.foldl (twelveEventUpdate A) r
  have hf := twelve_fetch_fold A letters is r
  have he : r'.2 = (twelvePhaseView w p t).letters := by
    funext i
    have hm : i ∈ is := List.mem_ofFn.mpr ⟨i, rfl⟩
    have hh := hf.2 i
    rw [if_pos hm] at hh
    exact hh
  have hx : xs = List.ofFn (fun i : Fin h => TwelveReadEvent.fetch i (letters i)) := by
    change (List.ofFn (id : Fin h → Fin h)).map
      (fun i => TwelveReadEvent.fetch i (letters i)) = _
    exact List.map_ofFn
  have hxs : twelveStepEvents w p t = xs ++ [.advance] := by
    unfold twelveStepEvents
    rw [hx]
  rw [hxs, List.foldl_append]
  change twelveSourceTick A r'.1 ⟨r'.2, fun _ _ => false⟩ = _
  rw [show r'.1 = r.1 from hf.1, he]
  simp only [twelvePhaseView]
/-- The expected events of the first t iterations of a phase. -/
def twelvePhaseEvents (w : List α) (p : TwelvePhaseCode h q) :
    ℕ → List (TwelveReadEvent α h)
  | 0 => []
  | t + 1 => twelvePhaseEvents w p t ++ twelveStepEvents w p t
theorem twelve_phase_events_effect (A : Machine α h q) (w : List α)
    (p : TwelvePhaseCode h q) (t : ℕ) (r : TwelveRegisters α h q) :
    ((twelvePhaseEvents w p t).foldl (twelveEventUpdate A) r).1 =
      twelvePhaseRun A w p r.1 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change ((twelvePhaseEvents w p t ++ twelveStepEvents w p t).foldl
        (twelveEventUpdate A) r).1 = twelveSourceTick A
          (twelvePhaseRun A w p r.1 t) (twelvePhaseView w p t)
      rw [List.foldl_append, twelve_step_events_effect, ih]
/-- Concatenate the fetch/update events of every certified phase. -/
def twelveDescriptorEvents (w : List α) :
    List (TwelvePhaseCode h q) → List (TwelveReadEvent α h)
  | [] => []
  | p :: ps => twelvePhaseEvents w p (p.duration.value w.length) ++
      twelveDescriptorEvents w ps
theorem twelve_descriptor_events_effect (A : Machine α h q) (w : List α)
    (ps : List (TwelvePhaseCode h q)) (r : TwelveRegisters α h q) :
    ((twelveDescriptorEvents w ps).foldl (twelveEventUpdate A) r).1 =
      twelveRunPhases A w ps r.1 := by
  induction ps generalizing r with
  | nil => rfl
  | cons p ps ih =>
      change ((twelvePhaseEvents w p (p.duration.value w.length) ++
        twelveDescriptorEvents w ps).foldl (twelveEventUpdate A) r).1 =
          twelveRunPhases A w ps (twelvePhaseRun A w p r.1 (p.duration.value w.length))
      rw [List.foldl_append, ih, twelve_phase_events_effect]
/-- A sequence of physical fetch/update events matching the
descriptor's semantic events yields exactly the language decision. -/
theorem twelve_descriptor_events_decision (A : Machine α h q) (hA : Deterministic A)
    (hD : DataIndependent false A) (a : α) (w : List α)
    (D : TwelveDescriptor h q) (hV : D.valid A a w.length) :
    A.halt (((twelveDescriptorEvents w D.phases).foldl (twelveEventUpdate A)
      (A.start, fun _ => none)).1) = some true ↔ Accepts false A w := by
  rw [twelve_descriptor_events_effect]
  exact twelve_descriptor_decision A hA hD a w D hV

/-! ### Event traces of an actual marker-only controller -/
def twelveEventRelevant : TwelveReadEvent α h → Bool
  | .idle => false
  | .fetch _ _ => true
  | .advance => true
theorem twelve_event_filter_effect (A : Machine α h q)
    (es : List (TwelveReadEvent α h)) (r : TwelveRegisters α h q) :
    es.foldl (twelveEventUpdate A) r =
      (es.filter twelveEventRelevant).foldl (twelveEventUpdate A) r := by
  induction es generalizing r with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | idle => exact ih r
      | fetch i v => exact ih (twelveEventUpdate A r (.fetch i v))
      | advance => exact ih (twelveEventUpdate A r .advance)
/-- A real sequence of marker-controller transitions, recording the
finite instruction at each source configuration and the actual probe
symbol there. Terminal padding does not produce events. -/
inductive TwelveEventPath {s : ℕ} (B : TwoWayMachine Unit 3 s) (w : List α)
    (instr : Fin s → TwelveMotionInstruction h) :
    Config 3 s → List (TwelveReadEvent α h) → Config 3 s → Prop
  | nil (c) : TwelveEventPath B w instr c [] c
  | tail {c d e es} :
      TwelveEventPath B w instr c es d →
      TwoWayStep false B (List.replicate w.length ()) d e →
      TwelveEventPath B w instr c
        (es ++ [twelveObservedEvent (instr d.state) (twoWayObserve false w d)]) e
/-- Required certificate of the physical motion program. The output
is a real terminating trace of a single finite marker controller,
not a length-indexed choice of transition tables. -/
structure TwelveMotionWitness (α : Type) (D : List (TwelveDescriptor h q)) where
  size : ℕ
  machine : TwoWayMachine Unit 3 size
  deterministic : TwoWayDeterministic machine
  instruction : Fin size → TwelveMotionInstruction h
  emptyTag : Fin size → Bool
  realizes : ∀ w : List α, ∃ es c,
    TwelveEventPath machine w instruction (twoWayInitial machine) es c ∧
    TwoWayTerminal false machine (List.replicate w.length ()) c ∧
    (emptyTag c.state = true ↔ w = []) ∧
    (1 ≤ w.length → ∃ d ∈ D, d.guard.holds w.length ∧
      es.filter twelveEventRelevant = twelveDescriptorEvents w d.phases)
/-- A deterministic two-way table has a unique configuration at every
padded time. This fact applies also to runs that never terminate. -/
theorem twelve_padded_unique {k q : ℕ} (A : TwoWayMachine α k q) (hA : TwoWayDeterministic A)
    (w : List α) (t : ℕ) (c d : Config k q)
    (hc : TwoWayPaddedReach false A w t c) (hd : TwoWayPaddedReach false A w t d) :
    c = d := by
  induction t generalizing c d with
  | zero => exact hc.trans hd.symm
  | succ t ih =>
      obtain ⟨u, hu, huc⟩ := hc
      obtain ⟨v, hv, hvd⟩ := hd
      have he := ih u v hu hv
      subst v
      rcases huc with hs | ⟨hec, ht⟩
      · rcases hvd with hs' | ⟨_, ht'⟩
        · exact twoWayStep_deterministic false A hA w hs hs'
        · exact (ht' _ hs).elim
      · rcases hvd with hs' | ⟨hed, _⟩
        · exact (ht _ hs').elim
        · exact hec.trans hed.symm
/-- Two reachable terminal configurations of a deterministic
two-way machine coincide. Padding aligns their finite arrival times. -/
theorem twelve_terminal_unique {k q : ℕ} (A : TwoWayMachine α k q)
    (hA : TwoWayDeterministic A) (w : List α) {c d : Config k q}
    (hc : Relation.ReflTransGen (TwoWayStep false A w) (twoWayInitial A) c)
    (hd : Relation.ReflTransGen (TwoWayStep false A w) (twoWayInitial A) d)
    (htc : TwoWayTerminal false A w c) (htd : TwoWayTerminal false A w d) : c = d := by
  have reach (e : Config k q)
      (hr : Relation.ReflTransGen (TwoWayStep false A w) (twoWayInitial A) e) :
      ∃ t, TwoWayPaddedReach false A w t e := by
    induction hr with
    | refl => exact ⟨0, rfl⟩
    | tail _ hs ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨t + 1, _, ht, Or.inl hs⟩
  have pad (e : Config k q) (t : ℕ) (hr : TwoWayPaddedReach false A w t e)
      (ht : TwoWayTerminal false A w e) (r : ℕ) :
      TwoWayPaddedReach false A w (t + r) e := by
    induction r with
    | zero => exact hr
    | succ r ih =>
        exact ⟨e, ih, Or.inr ⟨rfl, ht⟩⟩
  obtain ⟨t, ht⟩ := reach c hc
  obtain ⟨u, hu⟩ := reach d hd
  have hp := pad d u hu htd t
  rw [Nat.add_comm u t] at hp
  exact twelve_padded_unique A hA w (t + u) c d (pad c t ht htc u) hp
/-! ### Reduction from the simulator contract to the class inclusion -/
/-- Once the physical simulator contract is supplied, the class
inclusion follows from the certificate theorem. The empty alphabet
uses a constant decision and does not require a canonical letter. -/
theorem twelve_theorem_of_simulator (hS : twelveSimulatorStatement) :
    theorem12Statement := by
  classical
  intro α inst h hh L hL
  obtain ⟨q, A, hA, hD, he⟩ := hL
  by_cases hnon : Nonempty α
  · let a : α := Classical.choice hnon
    obtain ⟨D, hcert⟩ := twelveCertificateStatement_holds α h q A a hA
    obtain ⟨s, B, hB, hU, hlang⟩ := hS α inst h q A a hh D hA hD hcert
    exact ⟨s, B, hB, hU.1, hlang.trans he⟩
  · let answer : Bool := decide (([] : List α) ∈ L)
    refine ⟨1, twoWayConstant α 3 answer, twoWayConstant_deterministic α 3 answer,
      (twoWayConstant_uniformDuration α 3 false answer).1, ?_⟩
    rw [twoWayConstant_language]
    ext w
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons a _ => exact (hnon ⟨a⟩).elim
    subst w
    change answer = true ↔ ([] : List α) ∈ L
    change decide (([] : List α) ∈ L) = true ↔ ([] : List α) ∈ L
    exact decide_eq_true_iff
end
end Agafonov.MultiheadLanguage
#print axioms Agafonov.MultiheadLanguage.twelve_accepts_horizon
#print axioms Agafonov.MultiheadLanguage.twelve_canonical_positions
#print axioms Agafonov.MultiheadLanguage.twelve_phase_address
#print axioms Agafonov.MultiheadLanguage.twelve_phase_address_bound
#print axioms Agafonov.MultiheadLanguage.twelve_read_symbol_succ
#print axioms Agafonov.MultiheadLanguage.twelve_phase_view_eq
#print axioms Agafonov.MultiheadLanguage.twelve_source_tick_trace
#print axioms Agafonov.MultiheadLanguage.twelve_phase_run_correct
#print axioms Agafonov.MultiheadLanguage.twelve_run_phases_correct
#print axioms Agafonov.MultiheadLanguage.twelve_descriptor_decision
#print axioms Agafonov.MultiheadLanguage.twelve_guard_selector
#print axioms Agafonov.MultiheadLanguage.twelve_select_valid
#print axioms Agafonov.MultiheadLanguage.twelve_phase_probe_call
#print axioms Agafonov.MultiheadLanguage.twelve_horizon_capacity
#print axioms Agafonov.MultiheadLanguage.twelve_compare_calls
#print axioms Agafonov.MultiheadLanguage.twelve_step_events_effect
#print axioms Agafonov.MultiheadLanguage.twelve_phase_events_effect
#print axioms Agafonov.MultiheadLanguage.twelve_descriptor_events_effect
#print axioms Agafonov.MultiheadLanguage.twelve_descriptor_events_decision
#print axioms Agafonov.MultiheadLanguage.twelve_padded_unique
#print axioms Agafonov.MultiheadLanguage.twelve_theorem_of_simulator
#print axioms Agafonov.MultiheadLanguage.twelve_event_filter_effect
#print axioms Agafonov.MultiheadLanguage.twelve_terminal_unique
