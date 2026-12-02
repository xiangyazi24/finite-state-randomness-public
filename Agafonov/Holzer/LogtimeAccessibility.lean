import Agafonov.Holzer.UniformIndexedArithmetic

/-!
# Logarithmic-time reductions to monotone accessibility

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations*, Lemmas 7 and 14. The reduction convention is the
polynomial-growth symbol predicate of Buss (1987), Sections 2–3.
-/

namespace Agafonov.Holzer

open Logspace

/-- A deterministic finite-control random-access machine for the symbol
predicate of a reduction (Buss, Sections 2–3). The index tape starts
blank and a query reads the input at the binary address written there.
The queried output index is initially on a separate ordinary tape. -/
structure HolzerLogtimeMachine where
  control : ℕ
  alphabet : ℕ
  tapes : ℕ
  start : Option Bool → Fin control
  accept : Fin control → Bool
  query : Fin control → Bool
  next : Fin control → (Fin (tapes + 2) → Option (Bool ⊕ Fin alphabet)) →
    Option (Option Bool) →
    Option (Fin control ×
      (Fin (tapes + 2) → Option (Bool ⊕ Fin alphabet) × Move))

/-- One head and a semi-infinite tape for each work track in the Buss model. -/
structure HolzerLogtimeConfig (M : HolzerLogtimeMachine) where
  state : Fin M.control
  head : Fin (M.tapes + 2) → ℕ
  cells : Fin (M.tapes + 2) → ℕ → Option (Bool ⊕ Fin M.alphabet)

/-- Read the finite binary address up to the first non-bit symbol.
The finite support bound is only an evaluator bound on cells that
can have been written by actual preceding steps. -/
private def holzerLogtimeAddress (t : ℕ) (cell : ℕ → Option (Bool ⊕ Fin g)) : ℕ :=
  ((List.range (t + 1)).map cell |>.takeWhile (fun x => match x with
    | some (.inl _) => true
    | _ => false)).foldl (fun n x => match x with
      | some (.inl b) => 2 * n + b.toNat
      | _ => n) 0

/-- Initial work tapes for the symbol predicate, with the binary output
address on tape one and the random-access address on tape zero. -/
private def holzerLogtimeInitial (M : HolzerLogtimeMachine) (address : List Bool)
    (candidate : Option Bool) : HolzerLogtimeConfig M :=
  ⟨M.start candidate, fun _ => 0, fun i p =>
    if i.val = 1 then address[p]?.map Sum.inl else none⟩

/-- Evaluate the actual local instruction of a random-access machine. -/
private def holzerLogtimeAction (M : HolzerLogtimeMachine) (w : List Bool)
    (t : ℕ) (c : HolzerLogtimeConfig M) :=
  M.next c.state (fun i => c.cells i (c.head i))
    (if M.query c.state then some w[holzerLogtimeAddress t (c.cells 0)]? else none)

/-- Execute exactly the indicated number of local instructions. -/
private def holzerLogtimeRun (M : HolzerLogtimeMachine) (w address : List Bool)
    (candidate : Option Bool) : ℕ → Option (HolzerLogtimeConfig M)
  | 0 => some (holzerLogtimeInitial M address candidate)
  | t + 1 => (holzerLogtimeRun M w address candidate t).bind fun c =>
    (holzerLogtimeAction M w t c).map fun (s, a) =>
      ⟨s, fun i => (a i).2.apply (c.head i),
        fun i => Function.update (c.cells i) (c.head i) (a i).1⟩

/-- Buss reduction functions have polynomial output length and a
logarithmic-time random-access predicate for each output symbol,
including the blank past the end of the output. -/
def HolzerDLogtimeReduction (f : List Bool → List Bool) : Prop :=
  ∃ (M : HolzerLogtimeMachine) (C e K : ℕ), 0 < C ∧ 0 < K ∧
    (∀ w, (f w).length ≤ C * (w.length + 1)^e) ∧
    ∀ w address candidate, ∃ t c,
      t ≤ K * (Nat.log 2 (w.length + address.length + 2) + 1) ∧
      holzerLogtimeRun M w address candidate t = some c ∧
      holzerLogtimeAction M w t c = none ∧
      (M.accept c.state = true ↔
        (f w)[address.foldl (fun n b => 2 * n + b.toNat) 0]? = candidate)

/-- Lemma 7 with both graph languages fixed and completeness under
the output-symbol reduction convention of the cited source. -/
def HolzerLogtimeLemmaSevenStatement : Prop :=
  ∀ det, HolzerLayerGap det ∈ HolzerUniformClass Bool 2 det true ∧
    HolzerLayerGap det ∈ (if det then LogspaceL else LogspaceNL) ∧
    ∀ A ∈ (if det then LogspaceL else LogspaceNL),
      ∃ f, HolzerDLogtimeReduction f ∧ HolzerReduces f A (HolzerLayerGap det)

/-- Lemma 14 on the same encodings that satisfy Lemma 7. -/
def HolzerSharedAccessibilityLemmaFourteenStatement : Prop :=
  ∀ det, HolzerLayerGap det ∈ HolzerNuClass Bool 1 det false

/-- A canonical binary output address for the symbol query of Lemma 7.
Zero is permitted as the empty numeral or the single zero bit. -/
def HolzerCanonicalLogtimeAddress (address : List Bool) : Prop :=
  address = [] ∨ address = [false] ∨ ∃ rest, address = true :: rest

/-- The logarithmic-time symbol test of Lemma 7 on canonical addresses. -/
def HolzerCanonicalDLogtimeReduction (f : List Bool → List Bool) : Prop :=
  ∃ (M : HolzerLogtimeMachine) (C e K : ℕ), 0 < C ∧ 0 < K ∧
    (∀ w, (f w).length ≤ C * (w.length + 1)^e) ∧
    ∀ w address candidate, HolzerCanonicalLogtimeAddress address → ∃ t c,
      t ≤ K * (Nat.log 2 (w.length + address.length + 2) + 1) ∧
      holzerLogtimeRun M w address candidate t = some c ∧
      holzerLogtimeAction M w t c = none ∧
      (M.accept c.state = true ↔
        (f w)[address.foldl (fun n b => 2 * n + b.toNat) 0]? = candidate)

/-- Lemma 7 for binary addresses with bounded redundancy. -/
def HolzerCanonicalLogtimeLemmaSevenStatement : Prop :=
  ∀ det, HolzerLayerGap det ∈ HolzerUniformClass Bool 2 det true ∧
    HolzerLayerGap det ∈ (if det then LogspaceL else LogspaceNL) ∧
    ∀ A ∈ (if det then LogspaceL else LogspaceNL),
      ∃ f, HolzerCanonicalDLogtimeReduction f ∧ HolzerReduces f A (HolzerLayerGap det)

-- The output-address tape is the only tape that may initially differ.
private def AddressAgree {M : HolzerLogtimeMachine}
    (p : ℕ) (c d : HolzerLogtimeConfig M) : Prop :=
  c.state = d.state ∧ c.head = d.head ∧
    ∀ i j, i.val ≠ 1 ∨ j < p → c.cells i j = d.cells i j

private theorem addressAgree_initial (M : HolzerLogtimeMachine) (p : ℕ)
    (a b : List Bool) (h : ∀ j < p, a[j]? = b[j]?) (candidate : Option Bool) :
    AddressAgree p (holzerLogtimeInitial M a candidate)
      (holzerLogtimeInitial M b candidate) := by
  refine ⟨rfl, rfl, ?_⟩
  intro i j hj
  change (if i.val = 1 then a[j]?.map (Sum.inl : Bool → Bool ⊕ Fin M.alphabet) else none) =
    (if i.val = 1 then b[j]?.map Sum.inl else none)
  by_cases hi : i.val = 1
  · rcases hj with hne | hlt
    · exact (hne hi).elim
    · rw [if_pos hi, if_pos hi, h j hlt]
  · rw [if_neg hi, if_neg hi]

private theorem addressAgree_action {M : HolzerLogtimeMachine} {p t : ℕ}
    {c d : HolzerLogtimeConfig M} (h : AddressAgree p c d) (w : List Bool)
    (hc : ∀ i, c.head i ≤ t) (ht : t < p) :
    holzerLogtimeAction M w t c = holzerLogtimeAction M w t d := by
  have hobs : (fun i => c.cells i (c.head i)) = fun i => d.cells i (d.head i) := by
    funext i
    rw [← h.2.1]
    exact h.2.2 i _ (Or.inr ((hc i).trans_lt ht))
  have hquery : c.cells 0 = d.cells 0 := by
    funext j
    exact h.2.2 0 j (Or.inl (by simp))
  unfold holzerLogtimeAction
  rw [h.1, hobs, hquery]

private theorem move_apply_le (m : Move) (j : ℕ) : m.apply j ≤ j + 1 := by
  cases m <;> simp only [Move.apply] <;> omega

private theorem addressAgree_run (M : HolzerLogtimeMachine) (w a b : List Bool)
    (candidate : Option Bool) (p : ℕ) (h : ∀ j < p, a[j]? = b[j]?)
    (t : ℕ) (ht : t ≤ p) (c : HolzerLogtimeConfig M)
    (hc : holzerLogtimeRun M w a candidate t = some c) :
    ∃ d, holzerLogtimeRun M w b candidate t = some d ∧
      AddressAgree p c d ∧ ∀ i, c.head i ≤ t := by
  induction t generalizing c with
  | zero =>
    change some (holzerLogtimeInitial M a candidate) = some c at hc
    have he := Option.some.inj hc
    subst c
    exact ⟨holzerLogtimeInitial M b candidate, rfl,
      addressAgree_initial M p a b h candidate, fun _ => le_rfl⟩
  | succ t ih =>
    cases hr : holzerLogtimeRun M w a candidate t with
    | none => simp [holzerLogtimeRun, hr] at hc
    | some ca =>
      obtain ⟨cb, hr', hab, hbound⟩ := ih (by omega) ca hr
      have he := addressAgree_action hab w hbound (by omega)
      cases ha : holzerLogtimeAction M w t ca with
      | none => simp [holzerLogtimeRun, hr, ha] at hc
      | some inst =>
        have heq : c = ⟨inst.1, fun i => (inst.2 i).2.apply (ca.head i),
            fun i => Function.update (ca.cells i) (ca.head i) (inst.2 i).1⟩ := by
          simpa [holzerLogtimeRun, hr, ha] using hc.symm
        subst c
        refine ⟨⟨inst.1, fun i => (inst.2 i).2.apply (cb.head i),
          fun i => Function.update (cb.cells i) (cb.head i) (inst.2 i).1⟩,
          ?_, ⟨rfl, ?_, ?_⟩, ?_⟩
        · simp [holzerLogtimeRun, hr', ← he, ha]
        · rw [hab.2.1]
        · intro i j hj
          change Function.update (ca.cells i) (ca.head i) (inst.2 i).1 j =
            Function.update (cb.cells i) (cb.head i) (inst.2 i).1 j
          rw [hab.2.1]
          by_cases hp : j = cb.head i
          · rw [hp, Function.update_self, Function.update_self]
          · rw [Function.update_of_ne hp, Function.update_of_ne hp]
            exact hab.2.2 i j hj
        · intro i
          exact (move_apply_le _ _).trans (Nat.succ_le_succ (hbound i))

private theorem logtime_halt_blocks (M : HolzerLogtimeMachine) (w a : List Bool)
    (candidate : Option Bool) (t : ℕ) (c : HolzerLogtimeConfig M)
    (hr : holzerLogtimeRun M w a candidate t = some c)
    (ha : holzerLogtimeAction M w t c = none) (s : ℕ) (h : t < s) :
    holzerLogtimeRun M w a candidate s = none := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hs : s = t
    · subst s
      simp [holzerLogtimeRun, hr, ha]
    · simp [holzerLogtimeRun, ih (by omega)]

private theorem addressFold_zeros (p : ℕ) :
    (List.replicate p false).foldl (fun n b => 2 * n + b.toNat) 0 = 0 := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private theorem addressFold_from_one (s : ℕ) :
    ∀ r, (List.replicate s false).foldl (fun n b => 2 * n + b.toNat) r = r * 2 ^ s := by
  induction s with
  | zero => intro r; simp
  | succ s ih =>
    intro r
    rw [List.replicate_succ, List.foldl_cons]
    change (List.replicate s false).foldl (fun n b => 2 * n + b.toNat) (2 * r) =
      r * 2 ^ (s+1)
    rw [ih, pow_succ]
    ac_rfl

private theorem logtime_small_before_padding (n K : ℕ) :
    ∃ p, K * (Nat.log 2 (n + p + 2) + 1) < p := by
  let b := n + K + 2
  let m := 2 * b + 2
  let p := 2 ^ m
  refine ⟨p, ?_⟩
  have hb : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have hm : m ≤ 2 ^ (b + 1) := by
    rw [pow_succ]
    change 2 * b + 2 ≤ 2 ^ b * 2
    omega
  have hK : K + 1 ≤ 2 ^ (b + 1) := by
    apply (show K + 1 ≤ m by dsimp [m, b]; omega).trans hm
  have hsize : (K + 1) * m ≤ p := by
    calc
      _ ≤ 2 ^ (b + 1) * 2 ^ (b + 1) := Nat.mul_le_mul hK hm
      _ = p := by
        rw [← pow_add, show b + 1 + (b + 1) = m by dsimp [m]; omega]
  have hz : n + 2 < p := by
    have hl : m < p := Nat.lt_two_pow_self
    dsimp [m, b] at hl
    omega
  have hp : n + p + 2 < 2 ^ (m+1) := by
    rw [pow_succ]
    change n + p + 2 < p * 2
    omega
  have hlog : Nat.log 2 (n + p + 2) < m + 1 :=
    Nat.log_lt_of_lt_pow' (by dsimp [m]; omega) hp
  calc
    _ ≤ K * (m + 1) := Nat.mul_le_mul_left K (by omega)
    _ < (K + 1) * m := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      dsimp [m, b]
      omega
    _ ≤ p := hsize

/-- The arbitrary-address contract of Lemma 7 permits leading zeros on
a sequential tape. Its logarithmic time bound forces empty output. -/
theorem holzerLogtimeReduction_output_empty {f : List Bool → List Bool}
    (h : HolzerDLogtimeReduction f) (w : List Bool) : f w = [] := by
  obtain ⟨M, _, _, K, _, _, _, hquery⟩ := h
  cases hw : f w with
  | nil => rfl
  | cons bit rest =>
    obtain ⟨p, hp⟩ := logtime_small_before_padding w.length K
    let a := List.replicate p false
    let b := a ++ true :: List.replicate (f w).length false
    have hpref : ∀ j < p, a[j]? = b[j]? := by
      intro j hj
      change a[j]? = (a ++ true :: List.replicate (f w).length false)[j]?
      rw [List.getElem?_append_left (show j < a.length by
        simpa only [a, List.length_replicate] using hj)]
    have haz : a.foldl (fun n b => 2 * n + b.toNat) 0 = 0 := addressFold_zeros p
    have hbz : b.foldl (fun n b => 2 * n + b.toNat) 0 = 2 ^ (f w).length := by
      rw [show b = a ++ true :: List.replicate (f w).length false from rfl,
        List.foldl_append, haz, List.foldl_cons]
      change (List.replicate (f w).length false).foldl (fun n b => 2 * n + b.toNat) 1 =
        2 ^ (f w).length
      rw [addressFold_from_one, Nat.one_mul]
    obtain ⟨t, c, ht, hr, ha, hanswer⟩ := hquery w a (some bit)
    have ht' : t < p := (show t ≤ K * (Nat.log 2 (w.length + p + 2) + 1) by
      simpa only [a, List.length_replicate] using ht).trans_lt hp
    have haccept : M.accept c.state = true := hanswer.mpr (by rw [haz, hw]; rfl)
    obtain ⟨d, hd, hagree, hbound⟩ :=
      addressAgree_run M w a b (some bit) p hpref t ht'.le c hr
    have hdb : holzerLogtimeAction M w t d = none :=
      (addressAgree_action hagree w hbound ht').symm.trans ha
    obtain ⟨s, e, _, hs, he, hanswer'⟩ := hquery w b (some bit)
    have hst : t = s := by
      rcases lt_trichotomy t s with hlt | heq | hgt
      · rw [logtime_halt_blocks M w b (some bit) t d hd hdb s hlt] at hs
        cases hs
      · exact heq
      · rw [logtime_halt_blocks M w b (some bit) s e hs he t hgt] at hd
        cases hd
    subst s
    have hde := Option.some.inj (hd.symm.trans hs)
    have ha' : M.accept e.state = true := by
      rw [← hde, ← hagree.1]
      exact haccept
    have htape : (f w)[2 ^ (f w).length]? = none :=
      List.getElem?_eq_none_iff.mpr (Nat.lt_two_pow_self (n := (f w).length)).le
    have hbad := hanswer'.mp ha'
    rw [hbz, htape] at hbad
    cases hbad

private theorem layerGap_nil_rejected : ([] : List Bool) ∉ HolzerLayerGap true := by
  rintro ⟨I, hvalid, hw, _⟩
  cases hl : I.layers with
  | nil => exact (hvalid.1 hl).elim
  | cons r rs =>
    have he : I.tokens = .layer ::
        (layerGapRowsTokens r ++ rs.flatMap layerGapLayerTokens ++
          layerGapTerminalTokens I.terminal) := by
      simp [LayerGapInstance.tokens, hl, layerGapLayerTokens, List.append_assoc]
    change layerGapEncode I.tokens = [] at hw
    rw [he, layerGap_encode_cons] at hw
    cases hw

/-- Lemma 7 cannot hold with the arbitrary-address contract. The
deterministic layered language has an accepted nonempty encoding. -/
theorem holzerLogtimeLemmaSevenStatement_false : ¬ HolzerLogtimeLemmaSevenStatement := by
  intro h
  have hdet := h true
  let I : LayerGapInstance := ⟨[[[true]]], [true]⟩
  have hvalid : I.Valid true := by
    refine ⟨by simp [I], by simp [I], ?_⟩
    intro rows hrows
    have hrows' : rows = [[true]] := List.mem_singleton.mp hrows
    subst rows
    refine ⟨by simp, ?_⟩
    intro row hrow
    have hrow' : row = [true] := List.mem_singleton.mp hrow
    subst row
    decide
  have hr : LayerGapReach I.layers I.terminal 0 := by
    exact ⟨[true], 0, rfl, rfl, rfl⟩
  have hm : I.word ∈ HolzerLayerGap true := layerGap_encode_mem true I hvalid hr
  obtain ⟨f, hf, hred⟩ := hdet.2.2 (HolzerLayerGap true) hdet.2.1
  have he := (hred I.word).mp hm
  rw [holzerLogtimeReduction_output_empty hf I.word] at he
  exact layerGap_nil_rejected he

#print axioms holzerLogtimeReduction_output_empty
#print axioms holzerLogtimeLemmaSevenStatement_false

end Agafonov.Holzer
