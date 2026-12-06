module
public import Agafonov.AlgthermoLeaves.VisibleOptimalityTape
public import Agafonov.Algthermo.StorageAlternatives
public import Agafonov.Algthermo.PushdownDimension
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-!
# Stage-end rate of the visible macro gambler

For Theorem 7.9 of *Pushdown dimension is at least half of finite-state dimension*,
a finite parser tracks the three positions of each macro. The stack
restores the parser phase after each reversed stage. The stage-end
probability includes the exceptional wagers at the two half switches.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped Topology

/-- The limiting log-loss rate for a rational error parameter. -/
noncomputable def visibleMacroRate (ε : ℚ) : ℝ :=
  (1 + 2 * logBits (1 / (1 - (ε : ℝ)))) / 6

/-
The machine uses a distinguished bottom symbol and three macro tags.
Its transition table has no silent transitions and follows the binary
call/return action on every reachable configuration. The two half
switches and the initial exceptional bets are included in the cost.
-/

/-! The abstract stack excludes the permanent bottom. Tag 0 is a
filler, tag 1 represents the source bit zero, and tag 2 represents one.
The corresponding physical symbols are 1, 2, 3. -/

private abbrev VMState := Fin 8 × List (Fin 3)

private def vmInit : VMState := (1, [])

private def vmTop : List (Fin 3) → Fin 4
  | [] => 0
  | a :: _ => a.succ

private def vmConfig (s : VMState) : StackConfig (Fin 8) (Fin 4) :=
  match s.2 with
  | [] => ⟨s.1, 0, []⟩
  | a :: as => ⟨s.1, a.succ, as.map Fin.succ ++ [0]⟩

private theorem vmConfig_state (s : VMState) :
    (vmConfig s).state = s.1 := by
  rcases s with ⟨q, l⟩
  cases l <;> rfl

private theorem vmConfig_top (s : VMState) :
    (vmConfig s).top = vmTop s.2 := by
  rcases s with ⟨q, l⟩
  cases l <;> rfl

private theorem vmSucc_ne_zero (a : Fin 3) : a.succ ≠ (0 : Fin 4) := by
  intro h
  have hv := congrArg Fin.val h
  change a.val + 1 = 0 at hv
  omega

private theorem vmBottom (s : VMState) :
    vmTop s.2 = 0 ↔ (vmConfig s).tail.isEmpty = true := by
  rcases s with ⟨q, l⟩
  cases l with
  | nil => simp [vmTop, vmConfig]
  | cons a as =>
      have ha := vmSucc_ne_zero a
      have ht : (as.map Fin.succ ++ ([0] : List (Fin 4))).isEmpty = false := by
        cases as <;> rfl
      change a.succ = (0 : Fin 4) ↔
        (as.map Fin.succ ++ ([0] : List (Fin 4))).isEmpty = true
      rw [ht]
      simp [ha]

/- States 0,1: previous macro was forward/reverse, respectively.
   State 2: read the initial forward call.
   States 3,4: read the middle forward bit (source 0/1).
   States 5,6: read the initial reverse return, remembering the tag.
   State 7: read the middle reverse bit. -/
private def vmNext (q : Fin 8) (a : Fin 4) (b : Bit) : Fin 8 :=
  if q = 0 ∨ q = 1 then
    if b = 0 then 2 else if a = (1 : Fin 3).succ then 5 else 6
  else if q = 2 then
    if b = 0 then 4 else 3
  else if q = 3 ∨ q = 4 then 0
  else if q = 5 ∨ q = 6 then 7
  else 1

private def vmTag (q : Fin 8) : Fin 3 :=
  if q = 3 then 1 else if q = 4 then 2 else 0

private def vmReplacement (q : Fin 8) (a : Fin 4) (b : Bit) :
    List (Fin 4) :=
  if b = 0 then [(vmTag q).succ, a]
  else if a = 0 then [a] else []

private def vmTable (q : Fin 8) (a : Fin 4) :
    Option Bit → Option (Fin 8 × List (Fin 4))
  | none => none
  | some b => some (vmNext q a b, vmReplacement q a b)

private def vmStep (s : VMState) (b : Bit) : VMState :=
  (vmNext s.1 (vmTop s.2) b,
    if b = 0 then vmTag s.1 :: s.2 else s.2.tail)

private def vmZero (ε : ℚ) (q : Fin 8) : ℚ :=
  if q = 0 then 1 - ε
  else if q = 1 then ε
  else if q = 2 then 1 / 2
  else if q = 6 ∨ q = 7 then 0
  else 1

private def vmWeight (ε : ℚ) (q : Fin 8) (b : Bit) : ℚ :=
  if b = 0 then vmZero ε q else 1 - vmZero ε q

private theorem vmZero_bounds (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (q : Fin 8) : 0 ≤ vmZero ε q ∧ vmZero ε q ≤ 1 := by
  unfold vmZero
  split
  · constructor <;> linarith
  · split
    · constructor <;> linarith
    · split
      · norm_num
      · split <;> norm_num

private def vmWager (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (q : Fin 8) : Wager where
  weight := vmWeight ε q
  nonneg b := by
    have H := vmZero_bounds ε he he' q
    unfold vmWeight
    split
    · exact H.1
    · exact sub_nonneg.mpr H.2
  total := by
    rw [Fin.sum_univ_two]
    unfold vmWeight
    rw [ite_eq_left rfl, ite_eq_right (show (1 : Bit) ≠ 0 by decide)]
    ring

private def vmGambler (ε : ℚ) (he : 0 < ε) (he' : ε < 1) :
    PushdownGambler where
  states := 8
  symbols := 4
  start := vmConfig vmInit
  table := vmTable
  exclusive := by
    intro q a h
    cases h
  timing := .early
  start_late := by
    intro _
    rfl
  bet q _ := vmWager ε he he' q

private theorem vmSilent (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (c : (vmGambler ε he he').toPushdown.Config) :
    (vmGambler ε he he').toPushdown.control.silent c = false := rfl

/-- Every abstract transition implements the required physical operation,
including the return at the permanent bottom. -/
private theorem vmAdvance (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (s : VMState) (b : Bit) :
    (vmGambler ε he he').toPushdown.control.advance (vmConfig s) (some b) =
      some (vmConfig (vmStep s b)) := by
  let M : Control (StackConfig (Fin 8) (Fin 4)) :=
    (vmGambler ε he he').toPushdown.control
  change M.advance (vmConfig s) (some b) = some (vmConfig (vmStep s b))
  have hstep (c : StackConfig (Fin 8) (Fin 4)) :
      M.advance c (some b) =
        (match vmReplacement c.state c.top b ++ c.tail with
        | [] => none
        | a :: as => some (StackConfig.mk (vmNext c.state c.top b) a as)) := by
    have htable :
        (vmGambler ε he he').toPushdown.table c.state c.top (some b) =
          some (vmNext c.state c.top b, vmReplacement c.state c.top b) := by
      change vmTable c.state c.top (some b) = _
      rfl
    have advance_of_table (P : Pushdown) (d : P.Config) (a : Bit)
        (p : Fin P.states) (v : List (Fin P.symbols))
        (l : List (Fin P.symbols))
        (ht : P.table d.state d.top (some a) = some (p, v))
        (hl : v ++ d.tail = l) :
        P.control.advance d (some a) =
          List.casesOn (motive := fun _ => Option P.Config) l none
            (fun y ys => some (StackConfig.mk p y ys)) := by
      cases l <;> simp [Pushdown.control, ht, hl]
    dsimp only [M]
    cases hs : vmReplacement c.state c.top b ++ c.tail with
    | nil =>
        exact advance_of_table (vmGambler ε he he').toPushdown c b
          (vmNext c.state c.top b) (vmReplacement c.state c.top b)
          [] htable hs
    | cons y ys =>
        exact advance_of_table (vmGambler ε he he').toPushdown c b
          (vmNext c.state c.top b) (vmReplacement c.state c.top b)
          (y :: ys) htable hs
  rw [hstep]
  rcases s with ⟨q, l⟩
  cases l with
  | nil =>
      change
        (match vmReplacement q 0 b ++ ([] : List (Fin 4)) with
        | [] => none
        | a :: as => some (StackConfig.mk (vmNext q 0 b) a as)) =
        some (vmConfig (vmStep (q, []) b))
      rw [List.append_nil]
      by_cases hb : b = 0
      · simp [vmReplacement, vmStep, vmTop, vmConfig, hb]
      · simp [vmReplacement, vmStep, vmTop, vmConfig, hb]
  | cons a as =>
      change
        (match vmReplacement q a.succ b ++ (as.map Fin.succ ++ [0]) with
        | [] => none
        | c :: cs => some (StackConfig.mk (vmNext q a.succ b) c cs)) =
        some (vmConfig (vmStep (q, a :: as) b))
      by_cases hb : b = 0
      · simp [vmReplacement, vmStep, vmTop, vmConfig, hb]
      · rw [vmReplacement, ite_eq_right hb, ite_eq_right (vmSucc_ne_zero a)]
        cases as <;> simp [vmStep, vmTop, vmConfig, hb]

/-- The representation invariant is for all reachable configurations,
not just configurations on the coded witness. -/
private theorem vmTrace_shape (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (w : Word) :
    ∀ t (c : (vmGambler ε he he').toPushdown.Config) r,
      (vmGambler ε he he').toPushdown.control.trace w t = some (c, r) →
      ∃ s : VMState, c = vmConfig s := by
  let M := (vmGambler ε he he').toPushdown.control
  intro t
  induction t with
  | zero =>
      intro c r ht
      change some (vmConfig vmInit, (0 : ℕ)) = some (c, r) at ht
      exact ⟨vmInit, (congrArg Prod.fst (Option.some.inj ht)).symm⟩
  | succ t ih =>
      intro c r ht
      change M.trace w (t + 1) = some (c, r) at ht
      obtain ⟨d, u, hd⟩ := Control.trace_exists_before M w
        (Nat.le_succ t) ht
      obtain ⟨s, hs⟩ := ih d u hd
      subst d
      rcases Control.trace_adjacent_cases M w t (vmConfig s) c u r hd ht
        with hsil | hread
      · have hh := hsil.1
        change (vmGambler ε he he').toPushdown.control.silent
          (vmConfig s) = true at hh
        have H : false = true := (vmSilent ε he he' (vmConfig s)).symm.trans hh
        cases H
      · obtain ⟨_, b, _, ha, _⟩ := hread
        change (vmGambler ε he he').toPushdown.control.advance
          (vmConfig s) (some b) = some c at ha
        exact ⟨vmStep s b, Option.some.inj (ha.symm.trans (vmAdvance ε he he' s b))⟩

private theorem vmVisible (ε : ℚ) (he : 0 < ε) (he' : ε < 1) :
    Visible binaryAction (vmGambler ε he he') := by
  refine ⟨rfl, fun _ _ => rfl, ?_⟩
  intro w t r c b q v ht hv
  change StackConfig (Fin 8) (Fin 4) at c
  change Fin 8 at q
  change List (Fin 4) at v
  change vmTable c.state c.top (some b) = some (q, v) at hv
  change (match binaryAction b with
    | .call => ∃ a : Fin 4, v = [a, c.top]
    | .ret => v = (if c.tail.isEmpty then [c.top] else [])
    | .internal => v = [c.top])
  obtain ⟨s, hs⟩ := vmTrace_shape ε he he' w t c r ht
  subst c
  change some (vmNext (vmConfig s).state (vmConfig s).top b,
    vmReplacement (vmConfig s).state (vmConfig s).top b) =
      some (q, v) at hv
  have hl : vmReplacement (vmConfig s).state (vmConfig s).top b = v :=
    congrArg Prod.snd (Option.some.inj hv)
  rw [← hl, vmConfig_state, vmConfig_top]
  by_cases hb : b = 0
  · simp only [binaryAction, hb, ite_true, vmReplacement]
    exact ⟨(vmTag s.1).succ, rfl⟩
  · simp only [binaryAction, hb, ite_false, vmReplacement]
    by_cases ha : vmTop s.2 = 0
    · have htail := (vmBottom s).mp ha
      simp only [ha, ite_true, htail]
    · have htail : (vmConfig s).tail.isEmpty = false := by
        cases h : (vmConfig s).tail.isEmpty
        · rfl
        · exact (ha ((vmBottom s).mpr h)).elim
      simp only [ha, ite_false, htail, Bool.false_eq_true]

private def vmRun (s : VMState) (w : Word) : VMState :=
  w.foldl vmStep s

private theorem vmRun_append (s : VMState) (u v : Word) :
    vmRun s (u ++ v) = vmRun (vmRun s u) v :=
  List.foldl_append

private noncomputable def vmProduct (ε : ℚ) (s : VMState) :
    Word → ℝ
  | [] => 1
  | b :: w => (vmWeight ε s.1 b : ℝ) * vmProduct ε (vmStep s b) w

private theorem vmProduct_append (ε : ℚ) (s : VMState) (u v : Word) :
    vmProduct ε s (u ++ v) =
      vmProduct ε s u * vmProduct ε (vmRun s u) v := by
  induction u generalizing s with
  | nil => simp [vmProduct, vmRun]
  | cons a u ih =>
      change (vmWeight ε s.1 a : ℝ) * vmProduct ε (vmStep s a) (u ++ v) =
        ((vmWeight ε s.1 a : ℝ) * vmProduct ε (vmStep s a) u) *
          vmProduct ε (vmRun (vmStep s a) u) v
      rw [ih, mul_assoc]

/-- The real-time trace at a consumed rank is the abstract fold. -/
private theorem vmTrace (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (x : Tape) (n : ℕ) :
    ∀ r ≤ n,
      (vmGambler ε he he').toPushdown.control.trace (prefixList x n) r =
        some (vmConfig (vmRun vmInit (prefixList x r)), r) := by
  let M : Control (StackConfig (Fin 8) (Fin 4)) :=
    (vmGambler ε he he').toPushdown.control
  change ∀ r ≤ n, M.trace (prefixList x n) r =
    some (vmConfig (vmRun vmInit (prefixList x r)), r)
  intro r
  induction r with
  | zero =>
      intro _
      rfl
  | succ r ih =>
      intro hr
      have hlt : r < (prefixList x n).length := by
        rw [prefix_length]
        omega
      have hb : (prefixList x n)[r]? = some (x r) := by
        rw [List.getElem?_eq_getElem hlt]
        simp [prefixList]
      have hsnoc : prefixList x (r + 1) = prefixList x r ++ [x r] := by
        calc
          _ = prefixList x r ++ prefixList (fun i => x (r+i)) 1 :=
            prefix_add x r 1
          _ = _ := by simp [prefixList]
      have hrun :
          vmRun vmInit (prefixList x (r + 1)) =
            vmStep (vmRun vmInit (prefixList x r)) (x r) := by
        rw [hsnoc, vmRun_append]
        rfl
      let s₀ : VMState := vmRun vmInit (prefixList x r)
      have hsil : M.silent (vmConfig s₀) = false := vmSilent ε he he' _
      have had : M.advance (vmConfig s₀) (some (x r)) =
          some (vmConfig (vmStep s₀ (x r))) := vmAdvance ε he he' s₀ (x r)
      rw [hrun, Control.trace, ih (by omega)]
      change
        (if M.silent (vmConfig s₀) then
          (M.advance (vmConfig s₀) none).bind (fun c => some (c, r))
        else
          ((prefixList x n)[r]?).bind (fun b =>
            (M.advance (vmConfig s₀) (some b)).bind (fun c => some (c, r + 1)))) =
          some (vmConfig (vmStep s₀ (x r)), r + 1)
      rw [hsil]
      change ((prefixList x n)[r]?).bind (fun b =>
        (M.advance (vmConfig s₀) (some b)).bind (fun c => some (c, r + 1))) = _
      rw [hb]
      change (M.advance (vmConfig s₀) (some (x r))).bind
        (fun c => some (c, r + 1)) = _
      rw [had]
      rfl

private theorem vmSnapshot (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (x : Tape) (n r : ℕ) (hr : r ≤ n) :
    (vmGambler ε he he').toPushdown.control.snapshot .early
        (prefixList x n) r =
      some (vmConfig (vmRun vmInit (prefixList x r))) := by
  let M := (vmGambler ε he he').toPushdown.control
  apply Control.snapshot_eq_first_candidate M .early (prefixList x n)
    r r (vmConfig (vmRun vmInit (prefixList x r)))
    (vmTrace ε he he' x n r hr) (fun _ => vmSilent ε he he' _)
  intro t ht
  obtain ⟨c, hc, _⟩ := ht
  exact (Control.trace_rank_eq_time_of_noSilent M
    (vmSilent ε he he') (prefixList x n) t c r hc).le

private theorem vmDefined (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (x : Tape) (n : ℕ) :
    (vmGambler ε he he').toPushdown.control.Defined .early (prefixList x n) := by
  intro r hr
  have hr' : r ≤ n := by simpa only [prefix_length] using hr
  rw [vmSnapshot ε he he' x n r hr']
  rfl

private theorem vmWord_window (w : Word) :
    prefixList (fun i => (w[i]?).getD 0) w.length = w := by
  apply List.ext_getElem
  · exact prefix_length _ _
  · intro i hprefix hi
    have H : w[i]? = some w[i] := List.getElem?_eq_getElem hi
    calc
      _ = (w[i]?).getD 0 := List.getElem_ofFn
        (f := fun j : Fin w.length => (w[j.val]?).getD 0) hprefix
      _ = w[i] := by rw [H, Option.getD_some]

private noncomputable def vmHistory (ε : ℚ) (he : 0 < ε) (he' : ε < 1) :
    Word → Wager :=
  storageHistoryWager (vmGambler ε he he').toPushdown.control .early
    (fun c => (vmGambler ε he he').bet c.state c.top)

private theorem vmHistory_eq (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (w : Word) :
    vmHistory ε he he' w = vmWager ε he he' (vmRun vmInit w).1 := by
  have H := vmSnapshot ε he he'
    (fun i => (w[i]?).getD 0) w.length w.length le_rfl
  rw [vmWord_window] at H
  unfold vmHistory storageHistoryWager
  rw [H]
  change vmWager ε he he' (vmConfig (vmRun vmInit w)).state = _
  rw [vmConfig_state]

private theorem vmCausal (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (u w : Word) :
    causalWagerMass (vmHistory ε he he') u w =
      vmProduct ε (vmRun vmInit u) w := by
  induction w generalizing u with
  | nil => rfl
  | cons b w ih =>
      rw [causalWagerMass, vmHistory_eq, ih, vmRun_append]
      rfl

private theorem vmMass (ε : ℚ) (he : 0 < ε) (he' : ε < 1)
    (x : Tape) (n : ℕ) :
    (vmGambler ε he he').wordMass (prefixList x n) =
      vmProduct ε vmInit (prefixList x n) := by
  change mass (vmGambler ε he he').toPushdown.control .early
    (fun c => (vmGambler ε he he').bet c.state c.top)
    (prefixList x n) = _
  exact (storageMass_eq_causal_of_defined
    (vmGambler ε he he').toPushdown.control .early
    (fun c => (vmGambler ε he he').bet c.state c.top)
    x n (vmDefined ε he he' x n)).trans
      (vmCausal ε he he' [] (prefixList x n))

private theorem vmBit_cases (b : Bit) : b = 0 ∨ b = 1 := by
  have h := b.isLt
  by_cases hb : b.val = 0
  · exact Or.inl (Fin.ext hb)
  · exact Or.inr (Fin.ext (by omega))

private def vmTags (b : Bit) : List (Fin 3) :=
  if b = 0 then [1] else [2, 0, 0]

/-- One forward macro pushes its tag and any necessary fillers. -/
private theorem vmPhi (ε : ℚ) (q : Fin 8) (hq : q = 0 ∨ q = 1)
    (l : List (Fin 3)) (b : Bit) :
    vmRun (q, l) (phiCode b) = (0, vmTags b ++ l) ∧
      vmProduct ε (q, l) (phiCode b) = (vmWeight ε q 0 : ℝ) / 2 := by
  rcases hq with rfl | rfl <;>
    rcases vmBit_cases b with rfl | rfl <;>
    simp (config := {decide := true}) [phiCode, vmRun, vmProduct, vmStep,
      vmNext, vmTag, vmTags, vmWeight, vmZero] <;> ring

/-- The matching reverse macro pops exactly that stack word. -/
private theorem vmPsi (ε : ℚ) (q : Fin 8) (hq : q = 0 ∨ q = 1)
    (l : List (Fin 3)) (b : Bit) :
    vmRun (q, vmTags b ++ l) (psiCode b) = (1, l) ∧
      vmProduct ε (q, vmTags b ++ l) (psiCode b) =
        (vmWeight ε q 1 : ℝ) := by
  rcases hq with rfl | rfl <;>
    rcases vmBit_cases b with rfl | rfl <;>
    simp (config := {decide := true}) [psiCode, vmRun, vmProduct, vmStep,
      vmTop, vmNext, vmTag, vmTags, vmWeight, vmZero]

private theorem vmWeight_f0 (ε : ℚ) :
    (vmWeight ε 0 0 : ℝ) = 1 - (ε : ℝ) := by
  norm_num [vmWeight, vmZero]

private theorem vmWeight_f1 (ε : ℚ) :
    (vmWeight ε 0 1 : ℝ) = (ε : ℝ) := by
  norm_num [vmWeight, vmZero]

private theorem vmWeight_r0 (ε : ℚ) :
    (vmWeight ε 1 0 : ℝ) = (ε : ℝ) := by
  norm_num [vmWeight, vmZero]

private theorem vmWeight_r1 (ε : ℚ) :
    (vmWeight ε 1 1 : ℝ) = 1 - (ε : ℝ) := by
  norm_num [vmWeight, vmZero]

private def vmMirror (w : Word) : Word :=
  macroEncode phiCode w ++ macroEncode psiCode w.reverse

private theorem vmMirror_nil : vmMirror [] = [] := rfl

private theorem vmMirror_cons (b : Bit) (w : Word) :
    vmMirror (b :: w) = phiCode b ++ (vmMirror w ++ psiCode b) := by
  simp [vmMirror, macroEncode, List.reverse_cons, List.flatMap_append,
    List.append_assoc]

private noncomputable def vmBase (ε : ℚ) : ℝ :=
  (1 - (ε : ℝ)) ^ 2 / 2

private noncomputable def vmCorrection (ε : ℚ) : ℝ :=
  (ε : ℝ) ^ 2 / (1 - (ε : ℝ)) ^ 2

/-- The nested palindrome proof simultaneously restores the stack
and counts its mass. Only its outer first wager depends on the
incoming macro mode; the inner first reverse wager is a switch. -/
private theorem vmMirror_nonempty (ε : ℚ) (q : Fin 8)
    (hq : q = 0 ∨ q = 1) (l : List (Fin 3)) (b : Bit) (w : Word) :
    vmRun (q, l) (vmMirror (b :: w)) = (1, l) ∧
      vmProduct ε (q, l) (vmMirror (b :: w)) =
        ((vmWeight ε q 0 : ℝ) / 2) * (ε : ℝ) * vmBase ε ^ w.length := by
  induction w generalizing q l b with
  | nil =>
      have hf := vmPhi ε q hq l b
      have hr := vmPsi ε 0 (Or.inl rfl) l b
      constructor
      · rw [vmMirror_cons, vmMirror_nil, List.nil_append,
          vmRun_append, hf.1, hr.1]
      · rw [vmMirror_cons, vmMirror_nil, List.nil_append,
          vmProduct_append, hf.1, hf.2, hr.2, vmWeight_f1]
        simp
  | cons c w ih =>
      have hf := vmPhi ε q hq l b
      have hi := ih (q := (0 : Fin 8)) (l := vmTags b ++ l) (b := c)
        (Or.inl rfl)
      have hr := vmPsi ε 1 (Or.inr rfl) l b
      constructor
      · rw [vmMirror_cons, vmRun_append, hf.1, vmRun_append, hi.1, hr.1]
      · rw [vmMirror_cons, vmProduct_append, hf.1, hf.2,
          vmProduct_append, hi.1, hi.2, hr.2, vmWeight_f0, vmWeight_r1,
          List.length_cons, pow_succ]
        unfold vmBase
        ring

private theorem vmStage (ε : ℚ) (he' : ε < 1) (j : ℕ) :
    vmRun vmInit (visibleStage (j + 1)) = vmInit ∧
      vmProduct ε vmInit (visibleStage (j + 1)) =
        vmCorrection ε * vmBase ε ^ (lexStage (j + 1)).length := by
  have hlen : 0 < (lexStage (j + 1)).length := by
    rw [lexStage_length]
    positivity
  have hreal : (ε : ℝ) < 1 := by exact_mod_cast he'
  have hn : 1 - (ε : ℝ) ≠ 0 := (sub_pos.mpr hreal).ne'
  change vmRun vmInit (vmMirror (lexStage (j + 1))) = vmInit ∧
    vmProduct ε vmInit (vmMirror (lexStage (j + 1))) = _
  cases hw : lexStage (j + 1) with
  | nil => simp [hw] at hlen
  | cons b w =>
      have H := vmMirror_nonempty ε 1 (Or.inr rfl) [] b w
      refine ⟨H.1, H.2.trans ?_⟩
      rw [vmWeight_r0, List.length_cons, pow_succ]
      unfold vmCorrection vmBase
      field_simp [hn]

private def vmCount : ℕ → ℕ
  | 0 => 0
  | j + 1 => vmCount j + (lexStage (j + 1)).length

private theorem vmStage_length (j : ℕ) :
    (visibleStage j).length = 6 * (lexStage j).length := by
  rw [visibleStage_length, lexStage_length]
  ring

private theorem vmAssembly (ε : ℚ) (he' : ε < 1) (J : ℕ) :
    vmRun vmInit (stageAssembly visibleStage J) = vmInit ∧
      vmProduct ε vmInit (stageAssembly visibleStage J) =
        vmCorrection ε ^ J * vmBase ε ^ (vmCount J) ∧
      (stageAssembly visibleStage J).length = 6 * vmCount J := by
  induction J with
  | zero => simp [stageAssembly, vmRun, vmProduct, vmCount]
  | succ J ih =>
      have H := vmStage ε he' J
      constructor
      · rw [stageAssembly_succ, vmRun_append, ih.1, H.1]
      · constructor
        · rw [stageAssembly_succ, vmProduct_append, ih.1, ih.2.1, H.2,
            vmCount, pow_add, pow_succ]
          ring
        · rw [stageAssembly_succ, List.length_append, ih.2.2,
            vmStage_length, vmCount]
          omega

private theorem vmEndpoint_mass (ε : ℚ) (he : 0 < ε) (he' : ε < 1) (j : ℕ) :
    (vmGambler ε he he').wordMass
        (prefixList visibleWitnessTape (visibleHorizon j)) =
      vmCorrection ε ^ (j + 1) * vmBase ε ^ (vmCount (j + 1)) := by
  rw [vmMass, visibleWitness_prefix]
  exact (vmAssembly ε he' (j + 1)).2.1

private theorem vmEndpoint_length (ε : ℚ) (he' : ε < 1) (j : ℕ) :
    visibleHorizon j = 6 * vmCount (j + 1) :=
  (vmAssembly ε he' (j + 1)).2.2

private theorem vmBase_pos (ε : ℚ) (he' : ε < 1) : 0 < vmBase ε := by
  have h : (ε : ℝ) < 1 := by exact_mod_cast he'
  have hp : 0 < 1 - (ε : ℝ) := sub_pos.mpr h
  unfold vmBase
  positivity

private theorem vmCorrection_pos (ε : ℚ) (he : 0 < ε) (he' : ε < 1) :
    0 < vmCorrection ε := by
  have h : (ε : ℝ) < 1 := by exact_mod_cast he'
  have h0 : 0 < (ε : ℝ) := by exact_mod_cast he
  have hp : 0 < 1 - (ε : ℝ) := sub_pos.mpr h
  unfold vmCorrection
  positivity

private theorem vmLoss_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logBits (1 / (a*b)) = logBits (1/a) + logBits (1/b) := by
  unfold logBits
  rw [Real.log_div one_ne_zero (mul_ne_zero ha.ne' hb.ne'),
    Real.log_mul ha.ne' hb.ne',
    Real.log_div one_ne_zero ha.ne', Real.log_div one_ne_zero hb.ne']
  simp only [Real.log_one, zero_sub]
  ring

private theorem vmLoss_pow {a : ℝ} (ha : 0 < a) (n : ℕ) :
    logBits (1 / a^n) = (n : ℝ) * logBits (1/a) := by
  unfold logBits
  rw [Real.log_div one_ne_zero (pow_ne_zero _ ha.ne'), Real.log_pow,
    Real.log_div one_ne_zero ha.ne']
  simp only [Real.log_one, zero_sub]
  ring

private theorem vmBase_loss (ε : ℚ) (he' : ε < 1) :
    logBits (1 / vmBase ε) / 6 = visibleMacroRate ε := by
  have heR : (ε : ℝ) < 1 := by exact_mod_cast he'
  have hp : 0 < 1 - (ε : ℝ) := sub_pos.mpr heR
  have hbase : vmBase ε = (1/2 : ℝ) * (1 - (ε : ℝ))^2 := by
    unfold vmBase
    ring
  have hhalf : logBits (1 / (1/2 : ℝ)) = 1 := by
    have hh : (1 : ℝ) / (1/2) = 2 := by norm_num
    rw [hh]
    unfold logBits
    exact div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [hbase, vmLoss_mul (by norm_num : (0 : ℝ) < 1/2) (pow_pos hp 2),
    vmLoss_pow hp, hhalf]
  norm_num [visibleMacroRate]

private theorem vmHorizon_lower (j : ℕ) :
    (j + 1) * 2^(j + 1) ≤ visibleHorizon j := by
  unfold visibleHorizon
  rw [stageAssembly_succ, List.length_append, visibleStage_length, Nat.mul_assoc]
  omega

private theorem vmHorizon_pos (j : ℕ) : 0 < (visibleHorizon j : ℝ) :=
  Nat.cast_pos.mpr ((by positivity : 0 < (j + 1) * 2^(j + 1)).trans_le
    (vmHorizon_lower j))

private theorem vmSwitch_fraction_tendsto :
    Tendsto (fun j : ℕ => ((j + 1 : ℕ) : ℝ) / (visibleHorizon j : ℝ))
      atTop (𝓝 0) := by
  have hp : Tendsto (fun j : ℕ => (2 : ℝ)^(j + 1)) atTop atTop := by
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun j : ℕ => ((2 : ℝ)^(j + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hp
  apply squeeze_zero (fun j => by positivity) (fun j => ?_) hi
  have hpow : 0 < (2 : ℝ)^(j + 1) := by positivity
  have hcast : ((j + 1 : ℕ) : ℝ) * (2 : ℝ)^(j + 1) ≤
      (visibleHorizon j : ℝ) := by exact_mod_cast vmHorizon_lower j
  apply (div_le_iff₀ (vmHorizon_pos j)).2
  calc
    ((j + 1 : ℕ) : ℝ) ≤ (visibleHorizon j : ℝ) / (2 : ℝ)^(j + 1) :=
      (le_div_iff₀ hpow).2 hcast
    _ = ((2 : ℝ)^(j + 1))⁻¹ * (visibleHorizon j : ℝ) := by ring

private theorem vmEndpoint_rate (ε : ℚ) (he : 0 < ε) (he' : ε < 1) (j : ℕ) :
    logBits (1 / (vmGambler ε he he').wordMass
      (prefixList visibleWitnessTape (visibleHorizon j))) / (visibleHorizon j : ℝ) =
      visibleMacroRate ε +
        (((j + 1 : ℕ) : ℝ) / (visibleHorizon j : ℝ)) *
          logBits (1 / vmCorrection ε) := by
  have ha := vmBase_pos ε he'
  have hd := vmCorrection_pos ε he he'
  have hlen : (visibleHorizon j : ℝ) = 6 * (vmCount (j + 1) : ℝ) := by
    exact_mod_cast vmEndpoint_length ε he' j
  have hc : 0 < (vmCount (j + 1) : ℝ) := by
    have H := vmHorizon_pos j
    rw [hlen] at H
    linarith
  rw [vmEndpoint_mass, vmLoss_mul (pow_pos hd _) (pow_pos ha _),
    vmLoss_pow hd, vmLoss_pow ha, ← vmBase_loss ε he', hlen]
  field_simp [hc.ne']
  ring

/-- A visible gambler whose stage-end log-loss rate is the macro rate. -/
theorem exists_visibleMacroGambler_stageRate
    (ε : ℚ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ G : PushdownGambler,
      Visible binaryAction G ∧
      (∀ j : ℕ,
        0 < G.wordMass
          (prefixList visibleWitnessTape (visibleHorizon j))) ∧
      Tendsto
        (fun j : ℕ =>
          logBits
            (1 / G.wordMass
              (prefixList visibleWitnessTape (visibleHorizon j))) /
            (visibleHorizon j : ℝ))
        atTop (𝓝 (visibleMacroRate ε)) := by
  refine ⟨vmGambler ε hε hε', vmVisible ε hε hε', ?_, ?_⟩
  · intro j
    rw [vmEndpoint_mass]
    exact mul_pos (pow_pos (vmCorrection_pos ε hε hε') _)
      (pow_pos (vmBase_pos ε hε') _)
  · have H := (tendsto_const_nhds (x := visibleMacroRate ε)).add
      (vmSwitch_fraction_tendsto.mul_const (logBits (1 / vmCorrection ε)))
    have H' : Tendsto
        (fun j : ℕ => visibleMacroRate ε +
          (((j + 1 : ℕ) : ℝ) / (visibleHorizon j : ℝ)) *
            logBits (1 / vmCorrection ε))
        atTop (𝓝 (visibleMacroRate ε)) := by
      simpa only [zero_mul, add_zero] using H
    exact H'.congr (fun j => (vmEndpoint_rate ε hε hε' j).symm)

end Agafonov.Algthermo.Storage
