module
public import Agafonov.MultiheadLanguage.PatternBound
public import Agafonov.MultiheadLanguage.Splice
public import Agafonov.YaoRivest.NestedPairs
public import Agafonov.YaoRivest.PatternCounting
public import Agafonov.YaoRivest.Theorem1Languages
public import Agafonov.YaoRivest.Theorem1Splice
@[expose] public section

/-!
# The lower bound for the one-way head hierarchy

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
Theorem 1, necessity (P5--P8). Choose one accepting run per
equal-length mirrored tape. Its untimed pattern has bounded length,
a fixed first configuration, and a missed nested field pair.
The missed-coordinate pigeonhole then supplies two runs for the
splice contradiction.

One extra unused state in the finite configuration coding ensures
that the counting alphabet has at least two elements, even with
zero heads. No alteration of the actual machine is required.
-/

namespace Agafonov.YaoRivest

open Agafonov.MultiheadLanguage

private abbrev LowerPayload (b n : ℕ) := Fin b → Fin n → Bool

private def lowerWord (b n : ℕ) (f : LowerPayload b n) : List Sigma3 :=
  fieldsWord b n (sliceTuple b n f)

private def lowerTy (n p : ℕ) : ℕ := p / (n + 1)

private theorem lower_ty_mono (n : ℕ) : Monotone (lowerTy n) := by
  intro p p' h
  exact Nat.div_le_div_right h

private theorem lower_ty_zero (n : ℕ) : lowerTy n 0 = 0 := by
  simp [lowerTy]

/-- The fixed-layout tape includes its endmarker in the last interval. -/
private theorem lower_word_length (b n : ℕ) (hb : 1 ≤ b) (f : LowerPayload b n) :
    (lowerWord b n f).length + 1 = 2 * b * (n + 1) :=
  fieldsWord_length b n hb (sliceTuple b n f)

/-- Every configuration of a run starting at the initial configuration
is inside the tape including its endmarker. This uses the destination
bound of Step for each configuration other than the initial one. -/
private theorem lower_run_bound {k q : ℕ} (A : Machine Sigma3 k q)
    (w : List Sigma3) (ρ : List (Config k q)) (h0 : ρ.head? = some (initial A))
    (hr : IsRun true A w ρ) : ∀ c ∈ ρ, ∀ h, c.pos h ≤ w.length := by
  intro c hc h
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hc
  subst c
  cases j with
  | zero =>
    have hh : ρ[0]? = some (initial A) :=
      List.head?_eq_getElem?.symm.trans h0
    have hi : ρ[0] = initial A :=
      Option.some.inj ((getElem?_pos ρ 0 hj).symm.trans hh)
    rw [hi]
    exact Nat.zero_le _
  | succ j =>
    obtain ⟨_, _, _, _, _, hb⟩ := hr j hj
    exact hb h

private theorem lower_type_bound {k q b n : ℕ} (A : Machine Sigma3 k q)
    (hb : 1 ≤ b) (f : LowerPayload b n)
    (ρ : List (Config k q)) (h0 : ρ.head? = some (initial A))
    (hr : IsRun true A (lowerWord b n f) ρ) :
    ∀ c ∈ ρ, ∀ h, lowerTy n (c.pos h) < 2 * b := by
  intro c hc h
  have hp := lower_run_bound A (lowerWord b n f) ρ h0 hr c hc h
  have hl := lower_word_length b n hb f
  change c.pos h / (n + 1) < 2 * b
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < n + 1)).mpr
  omega

private theorem lower_pattern_length {k q b n : ℕ} (A : Machine Sigma3 k q)
    (hb : 1 ≤ b) (f : LowerPayload b n)
    (ρ : List (Config k q)) (h0 : ρ.head? = some (initial A))
    (hr : IsRun true A (lowerWord b n f) ρ) :
    (pattern (lowerTy n) ρ).length ≤ 1 + k * (2 * b - 1) :=
  pattern_length_le true A (lowerWord b n f) (lowerTy n) (lower_ty_mono n)
    (2 * b) (lower_ty_zero n) ρ hr h0 (lower_type_bound A hb f ρ h0 hr)

/-- A chosen accepting computation, including the endpoints needed by
the splice theorem. -/
private structure LowerRun {k q : ℕ} (A : Machine Sigma3 k q) (w : List Sigma3) where
  trace : List (Config k q)
  terminal : Config k q
  first : trace.head? = some (initial A)
  last : trace.getLast? = some terminal
  valid : IsRun true A w trace
  accepting : A.halt terminal.state = some true

private theorem lower_run_exists {k q b n : ℕ} (A : Machine Sigma3 k q)
    (hA : language true A = langPal b) (hb : 1 ≤ b) (f : LowerPayload b n) :
    Nonempty (LowerRun A (lowerWord b n f)) := by
  have hmem : lowerWord b n f ∈ language true A := by
    rw [hA]
    exact sliceWord_mem_langPal b n hb f
  have ha : Accepts true A (lowerWord b n f) := hmem
  obtain ⟨ρ, c, h0, he, hr, hc⟩ :=
    (accepts_iff_exists_run true A (lowerWord b n f)).mp ha
  exact ⟨⟨ρ, c, h0, he, hr, hc⟩⟩

/-- A finite alphabet for configuration codes. The state coordinate is
padded by one; the positional coordinate includes 0 through N. -/
private abbrev LowerCode (k q N : ℕ) := Fin (q + 1) × (Fin k → Fin (N + 1))

private def lowerEncode {k q : ℕ} (N : ℕ) (c : Config k q) : LowerCode k q N :=
  (⟨c.state.val, Nat.lt_succ_of_lt c.state.isLt⟩,
    fun i => ⟨min (c.pos i) N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

/-- Decode a code by using the start state as a default for the unused
state code. Real encoded configurations never use the default branch. -/
private def lowerDecode {k q : ℕ} (A : Machine Sigma3 k q) (N : ℕ)
    (c : LowerCode k q N) : Config k q :=
  ⟨if h : c.1.val < q then ⟨c.1.val, h⟩ else A.start,
    fun i => (c.2 i).val⟩

private theorem lower_decode_encode {k q : ℕ} (A : Machine Sigma3 k q)
    (N : ℕ) (c : Config k q) (hc : ∀ i, c.pos i ≤ N) :
    lowerDecode A N (lowerEncode N c) = c := by
  cases c with
  | mk state pos =>
    change (∀ i, pos i ≤ N) at hc
    change Config.mk (if h : state.val < q then ⟨state.val, h⟩ else A.start)
      (fun i => min (pos i) N) = ⟨state, pos⟩
    rw [dite_eq_left state.isLt]
    have hp : (fun i => min (pos i) N) = pos :=
      funext (fun i => Nat.min_eq_left (hc i))
    rw [hp]

private theorem lower_decode_list {k q : ℕ} (A : Machine Sigma3 k q) (N : ℕ)
    (l : List (Config k q)) (hb : ∀ c ∈ l, ∀ i, c.pos i ≤ N) :
    (l.map (lowerEncode N)).map (lowerDecode A N) = l := by
  rw [List.map_map]
  calc
    _ = l.map id := List.map_congr_left (fun c hc => lower_decode_encode A N c (hb c hc))
    _ = l := by simp

/-- Equal encoded lists of bounded configurations are equal as lists
of actual configurations, not just as lists of head types. -/
private theorem lower_code_list_inj {k q : ℕ} (A : Machine Sigma3 k q) (N : ℕ)
    (l l' : List (Config k q))
    (hl : ∀ c ∈ l, ∀ i, c.pos i ≤ N) (hl' : ∀ c ∈ l', ∀ i, c.pos i ≤ N)
    (he : l.map (lowerEncode N) = l'.map (lowerEncode N)) : l = l' :=
  (lower_decode_list A N l hl).symm.trans
    ((congrArg (List.map (lowerDecode A N)) he).trans (lower_decode_list A N l' hl'))

private theorem lower_code_card (k q N : ℕ) :
    Fintype.card (LowerCode k q N) = (q + 1) * (N + 1) ^ k := by
  change Fintype.card (Fin (q + 1) × (Fin k → Fin (N + 1))) = _
  rw [Fintype.card_prod, Fintype.card_pi_const, Fintype.card_fin, Fintype.card_fin]

/-- The padded coding alphabet has two or more elements even in the
zero-head case, because the actual start state witnesses q > 0. -/
private theorem lower_code_card_two {k q : ℕ} (A : Machine Sigma3 k q) (N : ℕ) :
    2 ≤ Fintype.card (LowerCode k q N) := by
  rw [lower_code_card]
  have hq := A.start.isLt
  have hq' : 2 ≤ q + 1 := by omega
  have hp : 0 < (N + 1) ^ k := pow_pos (by omega) _
  calc
    2 ≤ q + 1 := hq'
    _ = (q + 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (q + 1) * (N + 1) ^ k := Nat.mul_le_mul_left _ (by omega)

/-- The uncovered-pair condition needed at all retained configurations. -/
private def lowerMisses {k q : ℕ} (b : ℕ) (ty : ℕ → ℕ)
    (l : List (Config k q)) (a : Fin b) : Prop :=
  ∀ c ∈ l, ¬ ∃ s t : Fin k, s ≠ t ∧ typeVec ty c s = a.val ∧
    typeVec ty c t = 2 * b - 1 - a.val

/-- The combinatorial missed-pair theorem applied to the finite
trajectory of actual pattern entries. -/
private theorem lower_pattern_miss {k q b n : ℕ} (A : Machine Sigma3 k q)
    (hbad : k.choose 2 < b) (w : List Sigma3)
    (ρ : List (Config k q)) (hr : IsRun true A w ρ) :
    ∃ a : Fin b, lowerMisses b (lowerTy n) (pattern (lowerTy n) ρ) a := by
  let t : Fin (pattern (lowerTy n) ρ).length → Fin k → ℕ :=
    fun r => typeVec (lowerTy n) ((pattern (lowerTy n) ρ)[r.val]'r.isLt)
  have hm : ∀ r s, r ≤ s → ∀ i, t r i ≤ t s i := by
    intro r s hrs i
    change typeVec (lowerTy n) ((pattern (lowerTy n) ρ)[r.val]'r.isLt) i ≤
      typeVec (lowerTy n) ((pattern (lowerTy n) ρ)[s.val]'s.isLt) i
    exact pattern_typeVec_mono true A w (lowerTy n) (lower_ty_mono n) ρ hr
      r.val s.val hrs s.isLt i
  obtain ⟨a, ha, hunc⟩ := exists_uncovered k b t hm hbad
  refine ⟨⟨a, ha⟩, ?_⟩
  intro c hc hcov
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hc
  subst c
  obtain ⟨s, u, hsu, hs, hu⟩ := hcov
  exact hunc ⟨⟨j, hj⟩, s, u, hsu, hs, hu⟩

/-- Choosing an uncovered coordinate on the image of a pattern map
extends to the whole finite pattern space. Equal codes have equal
raw patterns, so the choice is independent of the representative.
Unrealized codes may use any coordinate. -/
private theorem lower_miss_choice {k q b n : ℕ} {P : Type}
    (hb : 1 ≤ b) (pat : LowerPayload b n → P)
    (raw : LowerPayload b n → List (Config k q))
    (hinj : ∀ f g, pat f = pat g → raw f = raw g)
    (hmiss : ∀ f, ∃ a : Fin b, lowerMisses b (lowerTy n) (raw f) a) :
    ∃ miss : P → Fin b, ∀ f, lowerMisses b (lowerTy n) (raw f) (miss (pat f)) := by
  classical
  have hex (p : P) : ∃ a : Fin b, ∀ f, pat f = p →
      lowerMisses b (lowerTy n) (raw f) a := by
    by_cases hp : ∃ f, pat f = p
    · obtain ⟨f, hf⟩ := hp
      obtain ⟨a, ha⟩ := hmiss f
      refine ⟨a, fun g hg => ?_⟩
      rw [hinj g f (hg.trans hf.symm)]
      exact ha
    · exact ⟨⟨0, by omega⟩, fun f hf => (hp ⟨f, hf⟩).elim⟩
  exact ⟨fun p => Classical.choose (hex p),
    fun f => Classical.choose_spec (hex (pat f)) f rfl⟩

/-- Yao and Rivest, Theorem 1, necessity: if `L_b` is accepted by a one-way
nondeterministic `k`-head automaton with coincidence sensing, then `b ≤ C(k, 2)`. -/
theorem lower_bound_heads (k b : ℕ) (hb : 1 ≤ b) (h : langPal b ∈ R Sigma3 k true) :
    b ≤ k.choose 2 := by
  classical
  by_contra hn
  have hbad : k.choose 2 < b := by omega
  obtain ⟨q, A, hA⟩ := h
  let T := 1 + k * (2 * b - 1)
  obtain ⟨n, hncut⟩ := exists_cutoff (q + 1) k b T
  let N := 2 * b * (n + 1)
  let C := LowerCode k q N
  have hT : 1 ≤ T := by
    change 1 ≤ 1 + k * (2 * b - 1)
    omega
  let startCode : C := lowerEncode N (initial A)
  let S : Set (List C) := {l | l.length ≤ T ∧ l.head? = some startCode}
  have hC : 2 ≤ Fintype.card C := lower_code_card_two A N
  obtain ⟨hfinite, hcard⟩ := card_patterns_lt startCode hC T hT
  have hfin : S.Finite := hfinite
  let : Fintype S := hfin.fintype
  have hcount : Fintype.card S < Fintype.card (Fin n → Bool) := by
    calc
      Fintype.card S = Nat.card S := Nat.card_eq_fintype_card.symm
      _ = S.ncard := Nat.card_coe_set_eq S
      _ < Fintype.card C ^ T := hcard
      _ < 2 ^ n := by
        change Fintype.card (LowerCode k q N) ^ T < 2 ^ n
        rw [lower_code_card]
        exact hncut
      _ = Fintype.card (Fin n → Bool) := by
        rw [Fintype.card_pi_const, Fintype.card_bool]
  let run : ∀ f : LowerPayload b n, LowerRun A (lowerWord b n f) :=
    fun f => Classical.choice (lower_run_exists A hA hb f)
  let raw : LowerPayload b n → List (Config k q) :=
    fun f => pattern (lowerTy n) (run f).trace
  have hrawLen (f : LowerPayload b n) : (raw f).length ≤ T :=
    lower_pattern_length A hb f (run f).trace (run f).first (run f).valid
  have hrawHead (f : LowerPayload b n) : (raw f).head? = some (initial A) := by
    change (pattern (lowerTy n) (run f).trace).head? = some (initial A)
    rw [pattern_head]
    exact (run f).first
  have hrawBound (f : LowerPayload b n) : ∀ c ∈ raw f, ∀ i, c.pos i ≤ N := by
    intro c hc i
    have hm : c ∈ (run f).trace :=
      (pattern_sublist (lowerTy n) (run f).trace).subset hc
    have hp := lower_run_bound A (lowerWord b n f) (run f).trace
      (run f).first (run f).valid c hm i
    have hw := lower_word_length b n hb f
    change c.pos i ≤ 2 * b * (n + 1)
    omega
  let pat : LowerPayload b n → S := fun f =>
    ⟨(raw f).map (lowerEncode N), by
      change ((raw f).map (lowerEncode N)).length ≤ T ∧
        ((raw f).map (lowerEncode N)).head? = some startCode
      constructor
      · rw [List.length_map]
        exact hrawLen f
      · rw [List.head?_map, hrawHead f]
        rfl⟩
  have hrawEq (f g : LowerPayload b n) (he : pat f = pat g) : raw f = raw g := by
    apply lower_code_list_inj A N (raw f) (raw g) (hrawBound f) (hrawBound g)
    exact congrArg Subtype.val he
  have hrawMiss (f : LowerPayload b n) :
      ∃ a : Fin b, lowerMisses b (lowerTy n) (raw f) a :=
    lower_pattern_miss (n := n) A hbad (lowerWord b n f) (run f).trace (run f).valid
  obtain ⟨miss, hmiss⟩ := lower_miss_choice hb pat raw hrawEq hrawMiss
  obtain ⟨f, g, he, hne, hrest⟩ :=
    exists_same_pattern_differ_at_miss b pat miss hcount
  let a := miss (pat f)
  have hpat : raw f = raw g := hrawEq f g he
  have hunc : lowerMisses b (lowerTy n) (raw f) a := hmiss f
  exact uncovered_splice_false A hA hb f g a hne hrest
    (run f).trace (run g).trace (run f).terminal (run g).terminal
    (run f).first (run f).last (run f).valid (run f).accepting
    (run g).first (run g).last (run g).valid (run g).accepting hpat hunc

end Agafonov.YaoRivest
