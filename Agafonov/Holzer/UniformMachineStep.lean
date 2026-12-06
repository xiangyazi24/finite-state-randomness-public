module
public import Agafonov.Holzer.UniformPack
public import Agafonov.Holzer.UniformRegIter
@[expose] public section

/-!
# Numerical simulation of the cursor machine

A cursor configuration is packed into one natural number; one machine step becomes an
arithmetic function of the tuple and of the packed configuration (Holzer, Lemma 7).
-/

namespace Agafonov.Holzer

open scoped BigOperators

section Defs

variable {r k q : ℕ}

/-- The radix for head positions: all positions are at most the tuple length plus one. -/
def tapeRadix (b : Fin r → ℕ) : ℕ := uniformTupleBefore b r + 2

theorem tapeRadix_eq (b : Fin r → ℕ) : tapeRadix b = (holzerTuple b).length + 2 := by
  unfold tapeRadix
  rw [uniformTupleBefore_total]

theorem tapeRadix_le_rBase (b : Fin r → ℕ) : tapeRadix b ≤ rBase b := by
  rw [tapeRadix_eq, holzerTuple_length]
  unfold rBase holzerIndexNorm
  omega

open scoped Classical in
/-- Classically selected action. -/
noncomputable def act0 (H : HolzerMachine Bool k q) (s : Fin q) (v : HolzerView Bool k) :
    Option (HolzerAction k q) :=
  if h : ∃ a, HolzerEnabled H.instruction s v a then some h.choose else none

theorem uniformCursorAction_eq_act0 (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) :
    uniformCursorAction H b x = act0 H x.state (uniformCursorView b x) := rfl

/-- The action selected at a natural-number state. -/
noncomputable def actN (H : HolzerMachine Bool k q) (s : ℕ) (v : HolzerView Bool k) :
    Option (HolzerAction k q) :=
  if hs : s < q then act0 H ⟨s, hs⟩ v else none

theorem actN_eq (H : HolzerMachine Bool k q) (s : Fin q) (v : HolzerView Bool k) :
    actN H s.val v = act0 H s v := by
  simp [actN, s.isLt]

/-- Decode a view from a packed code. -/
def viewOfCode (q : ℕ) {k : ℕ} (u : ℕ) : HolzerView Bool k :=
  fun h => symOfCode (u / q / 4 ^ h.val % 4)

/-- Packed code of a state and a view. -/
def uCode (q : ℕ) {k : ℕ} (s : Fin q) (v : HolzerView Bool k) : ℕ :=
  s.val + q * packDigits 4 (fun h : Fin k => symCode (v h))

theorem fin_pos' (s : Fin q) : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt

theorem uCode_mod (s : Fin q) (v : HolzerView Bool k) : uCode q s v % q = s.val :=
  state_pack_mod _ _ s.isLt

theorem uCode_view (s : Fin q) (v : HolzerView Bool k) : viewOfCode q (uCode q s v) = v := by
  funext h
  unfold viewOfCode uCode
  rw [state_pack_div (fin_pos' s) _ _ s.isLt,
    packDigits_digit (by norm_num) (fun h => symCode (v h)) (fun h => symCode_lt _) h,
    symOfCode_symCode]

/-- New-state table. -/
noncomputable def tabS (H : HolzerMachine Bool k q) (u : ℕ) : ℕ :=
  match actN H (u % q) (viewOfCode q u) with
  | none => u % q
  | some a => a.1.val

/-- Head-direction table. -/
noncomputable def tabD (H : HolzerMachine Bool k q) (h : Fin k) (u : ℕ) : ℕ :=
  match actN H (u % q) (viewOfCode q u) with
  | none => 1
  | some a => dirCode (a.2 h)

open scoped Classical in
/-- Indicator of a final state. -/
noncomputable def finalN (H : HolzerMachine Bool k q) (s : ℕ) : ℕ :=
  if ∃ hs : s < q, (⟨s, hs⟩ : Fin q) ∈ H.final then 1 else 0

/-- Blocked-final table. -/
noncomputable def tabF (H : HolzerMachine Bool k q) (u : ℕ) : ℕ :=
  match actN H (u % q) (viewOfCode q u) with
  | none => finalN H (u % q)
  | some _ => 0

theorem finalN_eq (H : HolzerMachine Bool k q) (s : Fin q) (hm : s ∈ H.final) :
    finalN H s.val = 1 := by
  classical
  unfold finalN
  rw [ite_eq_left ⟨s.isLt, hm⟩]

theorem finalN_eq' (H : HolzerMachine Bool k q) (s : Fin q) (hm : s ∉ H.final) :
    finalN H s.val = 0 := by
  classical
  unfold finalN
  rw [ite_eq_right]
  rintro ⟨_, h⟩
  exact hm h

theorem tabS_none (H : HolzerMachine Bool k q) (s : Fin q) (v : HolzerView Bool k)
    (h : act0 H s v = none) : tabS H (uCode q s v) = s.val := by
  simp only [tabS, uCode_mod, uCode_view, actN_eq, h]

theorem tabS_some (H : HolzerMachine Bool k q) (s : Fin q) (v : HolzerView Bool k)
    (a : HolzerAction k q) (h : act0 H s v = some a) : tabS H (uCode q s v) = a.1.val := by
  simp only [tabS, uCode_mod, uCode_view, actN_eq, h]

theorem tabD_none (H : HolzerMachine Bool k q) (s : Fin q) (v : HolzerView Bool k)
    (h : act0 H s v = none) (i : Fin k) : tabD H i (uCode q s v) = 1 := by
  simp only [tabD, uCode_mod, uCode_view, actN_eq, h]

theorem tabD_some (H : HolzerMachine Bool k q) (s : Fin q) (v : HolzerView Bool k)
    (a : HolzerAction k q) (h : act0 H s v = some a) (i : Fin k) :
    tabD H i (uCode q s v) = dirCode (a.2 i) := by
  simp only [tabD, uCode_mod, uCode_view, actN_eq, h]

theorem tabF_none (H : HolzerMachine Bool k q) (s : Fin q) (v : HolzerView Bool k)
    (h : act0 H s v = none) : tabF H (uCode q s v) = finalN H s.val := by
  simp only [tabF, uCode_mod, uCode_view, actN_eq, h]

theorem tabF_some (H : HolzerMachine Bool k q) (s : Fin q) (v : HolzerView Bool k)
    (a : HolzerAction k q) (h : act0 H s v = some a) : tabF H (uCode q s v) = 0 := by
  simp only [tabF, uCode_mod, uCode_view, actN_eq, h]

/-- Current head position encoded in a packed configuration. -/
def curPos (q : ℕ) {k : ℕ} (b : Fin r → ℕ) (x : ℕ) (h : Fin k) : ℕ :=
  x / q / tapeRadix b ^ h.val % tapeRadix b

/-- The packed table index of a packed configuration. -/
def uOf (q k : ℕ) (b : Fin r → ℕ) (x : ℕ) : ℕ :=
  x % q + q * packDigits 4 (fun h : Fin k => tapeV b (curPos q b x h))

/-- The arithmetic machine step on packed configurations. -/
noncomputable def stepFun (H : HolzerMachine Bool k q) (b : Fin r → ℕ) (x : ℕ) : ℕ :=
  tabS H (uOf q k b x) +
    q * packDigits (tapeRadix b)
      (fun h : Fin k => curPos q b x h + tabD H h (uOf q k b x) - 1)

/-- Packed code of a cursor configuration. -/
def codeOf (b : Fin r → ℕ) (x : UniformCursorConfig r k q) : ℕ :=
  x.state.val + q * packDigits (tapeRadix b) (fun h => (x.cur h).pos b)

/-- Packed code of the start configuration. -/
def startCode (H : HolzerMachine Bool k q) (b : Fin r → ℕ) : ℕ :=
  H.start.val + q * packDigits (tapeRadix b) (fun _ : Fin k => 1)

theorem startCode_eq (H : HolzerMachine Bool k q) (b : Fin r → ℕ) :
    startCode H b = codeOf b (uniformCursorStart H b) := by
  simp [startCode, codeOf, uniformCursorStart, UniformTupleCursor.uniformTupleCursor_start_pos]

theorem pos_lt_radix (b : Fin r → ℕ) (x : UniformCursorConfig r k q) (hx : x.Valid b)
    (h : Fin k) : (x.cur h).pos b < tapeRadix b := by
  have := UniformTupleCursor.Valid.pos_le (hx h)
  rw [tapeRadix_eq]
  omega

theorem codeOf_lt (b : Fin r → ℕ) (x : UniformCursorConfig r k q) (hx : x.Valid b) :
    codeOf b x < q * tapeRadix b ^ k :=
  state_pack_lt _ _ _ x.state.isLt (packDigits_lt _ (fun h => pos_lt_radix b x hx h))

theorem curPos_codeOf (b : Fin r → ℕ) (x : UniformCursorConfig r k q) (hx : x.Valid b)
    (h : Fin k) : curPos q b (codeOf b x) h = (x.cur h).pos b := by
  unfold curPos codeOf
  rw [state_pack_div (fin_pos' x.state) _ _ x.state.isLt]
  exact packDigits_digit (by unfold tapeRadix; omega) _ (fun h => pos_lt_radix b x hx h) h

theorem uOf_codeOf (b : Fin r → ℕ) (x : UniformCursorConfig r k q) (hx : x.Valid b) :
    uOf q k b (codeOf b x) = uCode q x.state (uniformCursorView b x) := by
  unfold uOf uCode
  have hm : codeOf b x % q = x.state.val := by
    unfold codeOf
    exact state_pack_mod _ _ x.state.isLt
  have hf : (fun h : Fin k => tapeV b (curPos q b (codeOf b x) h)) =
      fun h => symCode (uniformCursorView b x h) := by
    funext h
    rw [curPos_codeOf b x hx h]
    exact tapeV_sym b (x.cur h) (hx h)
  rw [hm, hf]

theorem dir_pos_formula (p p' : ℕ) (m : HolzerDir) (h : (p' : ℤ) = p + HolzerOffset m) :
    p' = p + dirCode m - 1 := by
  cases m <;> simp [HolzerOffset, dirCode] at h ⊢ <;> omega

theorem step_none_of (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q)
    (hact : act0 H x.state (uniformCursorView b x) = none) :
    uniformCursorStep H b x = none := by
  simp only [uniformCursorStep, uniformCursorAction_eq_act0, hact]

theorem step_some_of (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) (a : HolzerAction k q)
    (hact : act0 H x.state (uniformCursorView b x) = some a) :
    uniformCursorStep H b x = some ⟨a.1, fun i => (x.cur i).move b (a.2 i)⟩ := by
  simp only [uniformCursorStep, uniformCursorAction_eq_act0, hact]

theorem stepFun_codeOf (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) (hx : x.Valid b) :
    stepFun H b (codeOf b x) = codeOf b ((uniformCursorStep H b x).getD x) := by
  have hu := uOf_codeOf b x hx
  have hp := curPos_codeOf b x hx
  unfold stepFun
  rw [hu]
  simp only [hp]
  cases hact : act0 H x.state (uniformCursorView b x) with
  | none =>
      rw [step_none_of H b x hact]
      simp only [tabS_none H x.state _ hact, tabD_none H x.state _ hact, codeOf,
        Option.getD_none, Nat.add_sub_cancel]
  | some a =>
      have hsel := uniformCursorAction_selected H b x (a := a)
        (by rw [uniformCursorAction_eq_act0]; exact hact)
      have hleg := hsel.2
      have hpos : ∀ h, ((x.cur h).move b (a.2 h)).pos b =
          (x.cur h).pos b + dirCode (a.2 h) - 1 := by
        intro h
        have hm := UniformTupleCursor.move_valid (hx h) (a.2 h)
          (fun hl => (hleg h).1 hl) (fun hr => (hleg h).2 hr)
        exact dir_pos_formula _ _ _ hm.2
      rw [step_some_of H b x a hact]
      simp only [tabS_some H x.state _ a hact, tabD_some H x.state _ a hact,
        Option.getD_some, codeOf, hpos]

theorem getD_valid (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) (hx : x.Valid b) :
    ((uniformCursorStep H b x).getD x).Valid b := by
  cases hs : uniformCursorStep H b x with
  | none => simpa using hx
  | some y => simpa using uniformCursorStep_valid H b x hx y hs

theorem stepIter_invariant (H : HolzerMachine Bool k q) (b : Fin r → ℕ) :
    ∀ t, ∃ x : UniformCursorConfig r k q, x.Valid b ∧
      (stepFun H b)^[t] (startCode H b) = codeOf b x ∧
      (uniformCursorIter H b t = some x ∨
        ∃ t' < t, uniformCursorIter H b t' = some x ∧ uniformCursorStep H b x = none) := by
  intro t
  induction t with
  | zero =>
      refine ⟨uniformCursorStart H b,
        fun i => UniformTupleCursor.uniformTupleCursor_start_valid b, ?_, Or.inl ?_⟩
      · simpa using startCode_eq H b
      · simp [uniformCursorIter]
  | succ t ih =>
      obtain ⟨x, hv, hX, hcase⟩ := ih
      have hnext : (stepFun H b)^[t + 1] (startCode H b) =
          codeOf b ((uniformCursorStep H b x).getD x) := by
        rw [Function.iterate_succ_apply', hX, stepFun_codeOf H b x hv]
      rcases hcase with hit | ⟨t', ht', hit', hn⟩
      · cases hs : uniformCursorStep H b x with
        | none =>
            refine ⟨x, hv, ?_, Or.inr ⟨t, Nat.lt_succ_self t, hit, hs⟩⟩
            rw [hnext]
            simp [hs]
        | some y =>
            refine ⟨y, uniformCursorStep_valid H b x hv y hs, ?_, Or.inl ?_⟩
            · rw [hnext]
              simp [hs]
            · simp [uniformCursorIter, hit, hs]
      · refine ⟨x, hv, ?_, Or.inr ⟨t', by omega, hit', hn⟩⟩
        rw [hnext]
        simp [hn]

theorem iter_none_after (H : HolzerMachine Bool k q) (b : Fin r → ℕ) {t : ℕ}
    {y : UniformCursorConfig r k q} (hy : uniformCursorIter H b t = some y)
    (hn : uniformCursorStep H b y = none) :
    ∀ s, t < s → uniformCursorIter H b s = none := by
  have key : ∀ d, uniformCursorIter H b (t + 1 + d) = none := by
    intro d
    induction d with
    | zero => simp [uniformCursorIter, hy, hn]
    | succ d ih =>
        rw [show t + 1 + (d + 1) = (t + 1 + d) + 1 from rfl]
        simp [uniformCursorIter, ih]
  intro s hs
  have : s = t + 1 + (s - t - 1) := by omega
  rw [this]
  exact key _

theorem iter_blocked_unique (H : HolzerMachine Bool k q) (b : Fin r → ℕ) {t t' : ℕ}
    {x y : UniformCursorConfig r k q}
    (hx : uniformCursorIter H b t = some x) (hxn : uniformCursorStep H b x = none)
    (hy : uniformCursorIter H b t' = some y) (hyn : uniformCursorStep H b y = none) :
    x = y := by
  rcases lt_trichotomy t t' with h | h | h
  · have := iter_none_after H b hx hxn t' h
    rw [this] at hy
    simp at hy
  · subst h
    exact Option.some.inj (hx.symm.trans hy)
  · have := iter_none_after H b hy hyn t h
    rw [this] at hx
    simp at hx

open scoped Classical in
theorem tabF_spec (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (x : UniformCursorConfig r k q) (hx : x.Valid b) :
    tabF H (uOf q k b (codeOf b x)) =
      if uniformCursorStep H b x = none ∧ x.state ∈ H.final then 1 else 0 := by
  rw [uOf_codeOf b x hx]
  cases hact : act0 H x.state (uniformCursorView b x) with
  | none =>
      rw [tabF_none H x.state _ hact, step_none_of H b x hact]
      by_cases hm : x.state ∈ H.final
      · simp [finalN_eq H x.state hm, hm]
      · simp [finalN_eq' H x.state hm, hm]
  | some a =>
      rw [tabF_some H x.state _ a hact, step_some_of H b x a hact]
      simp

/-- The arithmetic acceptance test after `N` packed steps. -/
noncomputable def accFun (H : HolzerMachine Bool k q) (b : Fin r → ℕ) (N : ℕ) : ℕ :=
  tabF H (uOf q k b ((stepFun H b)^[N] (startCode H b)))

open scoped Classical in
theorem accFun_eq (H : HolzerMachine Bool k q) (b : Fin r → ℕ)
    (hdet : HolzerDeterministic H.instruction) (N : ℕ)
    (hN : q * ((holzerTuple b).length + 2) ^ k ≤ N) :
    accFun H b N = if HolzerUniformAccepts H (holzerTuple b) then 1 else 0 := by
  obtain ⟨x, hv, hX, hcase⟩ := stepIter_invariant H b N
  unfold accFun
  rw [hX, tabF_spec H b x hv]
  by_cases hacc : HolzerUniformAccepts H (holzerTuple b)
  · rw [ite_eq_left hacc, ite_eq_left]
    obtain ⟨t, ht, y, hy, hn, hf⟩ :=
      (uniformCursorAccept_iff_bounded H b hdet N hN).mp hacc
    rcases hcase with hit | ⟨t', ht', hit', hn'⟩
    · have := iter_none_after H b hy hn N ht
      rw [this] at hit
      simp at hit
    · have hxy := iter_blocked_unique H b hy hn hit' hn'
      subst hxy
      exact ⟨hn', hf⟩
  · rw [ite_eq_right hacc, ite_eq_right]
    rintro ⟨hn, hf⟩
    apply hacc
    rw [uniformCursorAccept_iff_bounded H b hdet (N + 1) (by omega)]
    rcases hcase with hit | ⟨t', ht', hit', hn'⟩
    · exact ⟨N, Nat.lt_succ_self N, x, hit, hn, hf⟩
    · exact ⟨t', by omega, x, hit', hn, hf⟩

theorem lt_pow_of_ge3 {B : ℕ} (hB : 3 ≤ B) : ∀ n : ℕ, n < B ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := lt_pow_of_ge3 hB n
      rw [pow_succ]
      nlinarith

theorem stepIter_lt (H : HolzerMachine Bool k q) {r : ℕ} (a : Fin r → ℕ) (t i : ℕ) :
    (stepFun H a)^[i] (startCode H a) <
      rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) ^ (q + k + 1) := by
  obtain ⟨x, hv, hX, _⟩ := stepIter_invariant H a i
  rw [hX]
  have h1 := codeOf_lt a x hv
  have hB := rBase_ge a
  have hs := rBase_snoc a t
  have hR := tapeRadix_le_rBase a
  have hB' : 3 ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) := by omega
  have hR' : tapeRadix a ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) := by omega
  generalize rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (r + 1) → ℕ) = B' at hB' hR' ⊢
  have h2 : q * tapeRadix a ^ k ≤ q * B' ^ k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR' _)
  have h3 : q < B' ^ q := lt_pow_of_ge3 hB' q
  have h4 : 0 < B' ^ k := pow_pos (by omega) k
  have h5 : q * B' ^ k < B' ^ q * B' ^ k := by nlinarith
  have h6 : B' ^ q * B' ^ k = B' ^ (q + k) := (pow_add _ _ _).symm
  have h7 : B' ^ (q + k) ≤ B' ^ (q + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

end Defs

end Agafonov.Holzer
