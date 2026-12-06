module
public import Agafonov.Closing.Holzer.BlockQueries
public import Agafonov.Holzer.ArbitraryDagWidth
public import Mathlib.Tactic.Ring
@[expose] public section

/-!
# Binary and finite-alphabet head equalities

Holzer (2002), Theorem 22 and Corollary 23. Fixed-size one-hot blocks
preserve the exponent of layered branching-program width in both
directions, and therefore preserve the exact number of heads.
-/

namespace Agafonov.Closing.Holzer

open Agafonov.Holzer

noncomputable section

private def address {n m N : ℕ} (h : n * m = N) (i : Fin n) (j : Fin m) : Fin N :=
  ⟨i.val * m + j.val, by
    rw [← h]
    calc
      i.val * m + j.val < (i.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ n * m := Nat.mul_le_mul_right m i.isLt⟩

private def quotient {n m : ℕ} (hm : 0 < m) (p : Fin (n * m)) : Fin n :=
  ⟨p.val / m, (Nat.div_lt_iff_lt_mul hm).mpr p.isLt⟩

private def residue {n m : ℕ} (hm : 0 < m) (p : Fin (n * m)) : Fin m :=
  ⟨p.val % m, Nat.mod_lt _ hm⟩

private def encodeInput {α : Type} {m n : ℕ} (enum : α ≃ Fin m) (hm : 0 < m)
    (x : Fin n → α) (p : Fin (n * m)) : Bool :=
  decide (enum (x (quotient hm p)) = residue hm p)

private def decodeInput {α : Type} {m n N : ℕ} (enum : α ≃ Fin m) (hm : 0 < m)
    (h : n * m = N) (x : Fin N → Bool) (i : Fin n) : α :=
  enum.symm (firstTrue ⟨0, hm⟩ (fun j => x (address h i j)))

private theorem find_single {m : ℕ} (j : Fin m) (js : List (Fin m)) (hj : j ∈ js) :
    js.find? (fun u => decide (j = u)) = some j := by
  induction js with
  | nil => simp at hj
  | cons a as ih =>
    by_cases h : j = a
    · subst a
      simp
    · have ht : j ∈ as := (List.mem_cons.mp hj).resolve_left h
      simpa [List.find?_cons, h] using ih ht

private theorem decode_encode {α : Type} {m n : ℕ} (enum : α ≃ Fin m) (hm : 0 < m)
    (x : Fin n → α) :
    decodeInput enum hm rfl (encodeInput enum hm x) = x := by
  funext i
  have hbit (j : Fin m) :
      encodeInput enum hm x (address rfl i j) = decide (enum (x i) = j) := by
    have hd : quotient hm (address rfl i j) = i := by
      apply Fin.ext
      change (i.val * m + j.val) / m = i.val
      rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hr : residue hm (address rfl i j) = j := by
      apply Fin.ext
      exact Nat.mul_add_mod_of_lt j.isLt
    simp only [encodeInput, hd, hr]
  simp only [decodeInput, hbit, firstTrue]
  rw [find_single (enum (x i)) _ (by simp)]
  simp

private theorem input_ofFn {α : Type} {n : ℕ} (x : Fin n → α)
    (h : (List.ofFn x).length = n) :
    HolzerGenBPInput (List.ofFn x) = fun j => x (Fin.cast h j) := by
  funext j
  simp only [HolzerGenBPInput, List.get_eq_getElem, List.getElem_ofFn]
  exact congrArg x (Fin.ext rfl)

private def replaceNode {α : Type} {m n b : ℕ} (enum : α ≃ Fin m) (hm : 0 < m) :
    HolzerGenNode Bool (n * m) b → HolzerGenNode α n b
  | .query p f => .query (quotient hm p) (fun a => f (decide (enum a = residue hm p)))
  | .split l r => .split l r
  | .relay r => .relay r

private def replaceQueries {α : Type} {m n : ℕ} (enum : α ≃ Fin m) (hm : 0 < m)
    (B : HolzerGenProgram Bool (n * m)) : HolzerGenProgram α n :=
  ⟨B.width, B.depth, B.start, B.final, fun t s => replaceNode enum hm (B.nodes t s)⟩

private theorem replace_det {α : Type} {m n : ℕ} (enum : α ≃ Fin m) (hm : 0 < m)
    (B : HolzerGenProgram Bool (n * m)) (hd : HolzerGenBPDeterministic B) :
    HolzerGenBPDeterministic (replaceQueries enum hm B) := by
  intro t s
  have hs := hd t s
  have hn : (replaceQueries enum hm B).nodes t s = replaceNode enum hm (B.nodes t s) := rfl
  rw [hn]
  cases h : B.nodes t s with
  | query | relay => trivial
  | split => simp [h] at hs

private theorem replace_reach {α : Type} {m n : ℕ} (enum : α ≃ Fin m) (hm : 0 < m)
    (B : HolzerGenProgram Bool (n * m)) (x : Fin n → α) (t : ℕ) (r : Fin B.width) :
    HolzerGenBPReach (replaceQueries enum hm B) x t r ↔
      HolzerGenBPReach B (encodeInput enum hm x) t r := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    change (∃ (h : t < B.depth) (s : Fin B.width),
      HolzerGenBPReach (replaceQueries enum hm B) x t s ∧
      HolzerGenBranchStep x (replaceNode enum hm (B.nodes ⟨t, h⟩ s)) r) ↔
      ∃ (h : t < B.depth) (s : Fin B.width),
        HolzerGenBPReach B (encodeInput enum hm x) t s ∧
        HolzerGenBranchStep (encodeInput enum hm x) (B.nodes ⟨t, h⟩ s) r
    have hstep (h : t < B.depth) (s : Fin B.width) :
        HolzerGenBranchStep x (replaceNode enum hm (B.nodes ⟨t, h⟩ s)) r ↔
          HolzerGenBranchStep (encodeInput enum hm x) (B.nodes ⟨t, h⟩ s) r := by
      cases B.nodes ⟨t, h⟩ s <;> rfl
    simp only [ih, hstep]

private theorem replace_accepts {α : Type} {m n : ℕ} (enum : α ≃ Fin m) (hm : 0 < m)
    (B : HolzerGenProgram Bool (n * m)) (x : Fin n → α) :
    HolzerGenBPAccepts (replaceQueries enum hm B) x ↔
      HolzerGenBPAccepts B (encodeInput enum hm x) := by
  change (∃ r : Fin B.width, HolzerGenBPReach (replaceQueries enum hm B) x B.depth r ∧ r ∈ B.final) ↔
    ∃ r : Fin B.width, HolzerGenBPReach B (encodeInput enum hm x) B.depth r ∧ r ∈ B.final
  simp only [replace_reach]

private def blockLanguage {α : Type} {m : ℕ} (enum : α ≃ Fin m) (hm : 0 < m)
    (L : Set (List α)) : Set (List Bool) :=
  {w | ∃ h : (w.length / m) * m = w.length,
    List.ofFn (decodeInput enum hm h (HolzerGenBPInput w)) ∈ L}

private theorem blockLanguage_encoded {α : Type} {m n : ℕ}
    (enum : α ≃ Fin m) (hm : 0 < m) (L : Set (List α)) (x : Fin n → α) :
    List.ofFn (encodeInput enum hm x) ∈ blockLanguage enum hm L ↔ List.ofFn x ∈ L := by
  let w := List.ofFn (encodeInput enum hm x)
  have hw : w.length = n * m := List.length_ofFn
  change (∃ h : (w.length / m) * m = w.length,
    List.ofFn (decodeInput enum hm h (HolzerGenBPInput w)) ∈ L) ↔ _
  have hd : w.length / m = n := by rw [hw, Nat.mul_div_cancel _ hm]
  have input_eq := input_ofFn (encodeInput enum hm x) hw
  have hdecode {a b : ℕ} (ha : a = n) (hb : b = n * m)
      (hc : a * m = b) (z : Fin b → Bool)
      (hz : z = fun j => encodeInput enum hm x (Fin.cast hb j)) :
      List.ofFn (decodeInput enum hm hc z) = List.ofFn x := by
    subst a
    subst b
    have he : z = encodeInput enum hm x := by simpa using hz
    rw [he]
    exact congrArg List.ofFn (decode_encode enum hm x)
  constructor
  · rintro ⟨h, ht⟩
    rwa [hdecode hd hw h _ input_eq] at ht
  · intro ht
    have h : (w.length / m) * m = w.length := by rw [hd, hw]
    exact ⟨h, by rwa [hdecode hd hw h _ input_eq]⟩

private def rejectProgram (n : ℕ) : HolzerGenProgram Bool n :=
  ⟨1, 0, 0, ∅, fun t => t.elim0⟩

private def binaryFamily {α : Type} {m : ℕ} (enum : α ≃ Fin m) (hm : 0 < m)
    (B : (n : ℕ) → HolzerGenProgram α n) (N : ℕ) : HolzerGenProgram Bool N :=
  if h : (N / m) * m = N then
    blockQueryProgram (address h) enum.symm ⟨0, hm⟩ (B (N / m))
  else rejectProgram N

private theorem blockLanguage_forward {α : Type} {m : ℕ} (enum : α ≃ Fin m)
    (hm : 0 < m) {k : ℕ} {det : Bool} {L : Set (List α)}
    (hL : L ∈ HolzerGenBPClass α k det) :
    blockLanguage enum hm L ∈ HolzerGenBPClass Bool k det := by
  obtain ⟨_, _, hk, B, C, D, e, hC, hD, hb, hL⟩ := hL
  refine ⟨inferInstance, inferInstance, hk, binaryFamily enum hm B,
    2 * C, D * (m + 1), e, by omega, Nat.mul_pos hD (Nat.succ_pos _), ?_, ?_⟩
  · intro N
    by_cases h : (N / m) * m = N
    · simp only [binaryFamily, dite_eq_left h]
      have hle : N / m ≤ N := Nat.div_le_self _ _
      refine ⟨?_, ?_, fun hd => blockQueryProgram_det _ _ _ _ ((hb _).2.2 hd)⟩
      · rw [blockQueryProgram_width]
        calc
          _ ≤ 2 * (C * (N / m + 2)^k) := Nat.mul_le_mul_left _ (hb _).1
          _ ≤ 2 * (C * (N + 2)^k) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          _ = _ := by ac_rfl
      · rw [blockQueryProgram_depth]
        calc
          _ ≤ (D * (N / m + 1)^e) * (m + 1) := Nat.mul_le_mul_right _ (hb _).2.1
          _ ≤ (D * (N + 1)^e) * (m + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          _ = _ := by ac_rfl
    · simp only [binaryFamily, dite_eq_right h, rejectProgram]
      exact ⟨Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))),
        Nat.zero_le _, fun _ t => t.elim0⟩
  · intro w
    change (∃ h : (w.length / m) * m = w.length,
      List.ofFn (decodeInput enum hm h (HolzerGenBPInput w)) ∈ L) ↔ _
    by_cases h : (w.length / m) * m = w.length
    · simp only [binaryFamily, dite_eq_left h, blockQueryProgram_accepts]
      let y := decodeInput enum hm h (HolzerGenBPInput w)
      have hf (u : List α) (n : ℕ) (he : u.length = n) (z : Fin n → α)
          (hz : HolzerGenBPInput u = fun j => z (Fin.cast he j)) :
          u ∈ L ↔ HolzerGenBPAccepts (B n) z := by
        subst n
        simpa [hz] using hL u
      exact (show (∃ h' : (w.length / m) * m = w.length,
          List.ofFn (decodeInput enum hm h' (HolzerGenBPInput w)) ∈ L) ↔ List.ofFn y ∈ L from
        ⟨fun ⟨_, ht⟩ => ht, fun ht => ⟨h, ht⟩⟩).trans
        (hf _ _ List.length_ofFn y (input_ofFn _ _))
    · simp only [binaryFamily, dite_eq_right h]
      constructor
      · rintro ⟨he, _⟩
        exact (h he).elim
      · rintro ⟨r, _, hr⟩
        exact (Finset.notMem_empty r hr).elim

private theorem blockLanguage_backward {α : Type} [Fintype α] [Nonempty α] {m : ℕ}
    (enum : α ≃ Fin m) (hm : 0 < m) {k : ℕ} {det : Bool} {L : Set (List α)}
    (hL : blockLanguage enum hm L ∈ HolzerGenBPClass Bool k det) :
    L ∈ HolzerGenBPClass α k det := by
  obtain ⟨_, _, hk, B, C, D, e, hC, hD, hb, hL⟩ := hL
  refine ⟨inferInstance, inferInstance, hk, fun n => replaceQueries enum hm (B (n * m)),
    C * m^k, D * m^e, e, Nat.mul_pos hC (Nat.pow_pos hm), Nat.mul_pos hD (Nat.pow_pos hm),
    ?_, ?_⟩
  · intro n
    have htwo : n * m + 2 ≤ m * (n + 2) := by rw [Nat.mul_add, Nat.mul_comm m n]; omega
    have hone : n * m + 1 ≤ m * (n + 1) := by rw [Nat.mul_add, Nat.mul_comm m n]; omega
    refine ⟨?_, ?_, fun hd => replace_det _ _ _ ((hb _).2.2 hd)⟩
    · calc
        _ ≤ C * (n * m + 2)^k := (hb _).1
        _ ≤ C * (m * (n + 2))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htwo _)
        _ = _ := by rw [mul_pow]; ac_rfl
    · calc
        _ ≤ D * (n * m + 1)^e := (hb _).2.1
        _ ≤ D * (m * (n + 1))^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hone _)
        _ = _ := by rw [mul_pow]; ac_rfl
  · intro w
    rw [replace_accepts]
    let x := HolzerGenBPInput w
    let y := encodeInput enum hm x
    have hf (u : List Bool) (N : ℕ) (he : u.length = N) (z : Fin N → Bool)
        (hz : HolzerGenBPInput u = fun j => z (Fin.cast he j)) :
        u ∈ blockLanguage enum hm L ↔ HolzerGenBPAccepts (B N) z := by
      subst N
      simpa [hz] using hL u
    have hx : List.ofFn x = w := List.ofFn_get _
    calc
      w ∈ L ↔ List.ofFn x ∈ L := by rw [hx]
      _ ↔ List.ofFn y ∈ blockLanguage enum hm L := (blockLanguage_encoded enum hm L x).symm
      _ ↔ _ := hf (List.ofFn y) _ List.length_ofFn y (input_ofFn _ _)

/-- A binary equality of two fixed head classes lifts to all finite
nonempty alphabets (Holzer, Theorem 22). -/
theorem nuAlphabetEquality_of_binary {l r : ℕ} {det : Bool}
    (hl : 0 < l) (hr : 0 < r)
    (h : HolzerNuClass Bool l det false = HolzerNuClass Bool r det false) :
    HolzerNuAlphabetEquality l r det := by
  intro α finite nonempty
  let := finite
  let := nonempty
  let enum := Fintype.equivFin α
  have hm : 0 < Fintype.card α := Fintype.card_pos
  rw [HolzerGenLemmaTwelveStatement_holds Bool l hl det,
    HolzerGenLemmaTwelveStatement_holds Bool r hr det] at h
  rw [HolzerGenLemmaTwelveStatement_holds α l hl det,
    HolzerGenLemmaTwelveStatement_holds α r hr det]
  ext L
  exact (⟨fun hL => blockLanguage_backward enum hm (h ▸ blockLanguage_forward enum hm hL),
    fun hL => blockLanguage_backward enum hm (h.symm ▸ blockLanguage_forward enum hm hL)⟩ :
    L ∈ HolzerGenBPClass α l det ↔ L ∈ HolzerGenBPClass α r det)

end

end Agafonov.Closing.Holzer

namespace Agafonov.Holzer

/-- Holzer, Theorem 22, with the equality assumed on binary words. -/
theorem HolzerBinaryTheoremTwentyTwo_holds : HolzerBinaryTheoremTwentyTwoStatement := by
  intro k l r det hk hl hr h
  exact HolzerTheoremTwentyTwoStatement_holds k l r hk hl hr det
    (Closing.Holzer.nuAlphabetEquality_of_binary hl hr h) Bool inferInstance inferInstance

/-- Holzer, Corollary 23, with the collapse assumed on binary words. -/
theorem HolzerBinaryCorollaryTwentyThree_holds : HolzerBinaryCorollaryTwentyThreeStatement := by
  intro k det hk h j hj
  exact HolzerCorollaryTwentyThreeStatement_holds k hk det
    (Closing.Holzer.nuAlphabetEquality_of_binary hk (by omega) h) j hj
    Bool inferInstance inferInstance


end Agafonov.Holzer
