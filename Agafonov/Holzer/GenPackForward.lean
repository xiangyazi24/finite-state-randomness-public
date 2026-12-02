import Agafonov.Holzer.GenPackSimulation
import Mathlib.Tactic.Ring

namespace Agafonov.Holzer

open scoped Classical

noncomputable section

local instance holzerPackForwardTapeInstance (α : Type) [Fintype α] :
    Fintype (HolzerTapeSym α) :=
  holzerPackTapeFintype α

/-- Transport a program across equality of its input lengths. -/
def holzerPackTransport {β : Type} {N M : ℕ} (h : N = M)
    (B : HolzerGenProgram β N) : HolzerGenProgram β M :=
  h ▸ B

/-- Invalid power lengths use a width-one, zero-depth rejecting program
(Holzer, Lemma 20). -/
def holzerPackReject (β : Type) (N : ℕ) : HolzerGenProgram β N where
  width := 1
  depth := 0
  start := 0
  final := ∅
  nodes := fun t _ => Fin.elim0 t

theorem holzerPackReject_accepts {β : Type} {N : ℕ} (x : Fin N → β) :
    ¬ HolzerGenBPAccepts (holzerPackReject β N) x := by
  rintro ⟨s, _, hs⟩
  exact (Finset.notMem_empty _ hs).elim

theorem holzerPackReject_det (β : Type) (N : ℕ) :
    HolzerGenBPDeterministic (holzerPackReject β N) := by
  intro t
  exact Fin.elim0 t

/-- No uniform root algorithm is required: each length has its own
program. The valid root is unique by positivity of the packing exponent. -/
def holzerPackFamily {α : Type} [Fintype α] {k : ℕ}
    (a : α) (hk : 0 < k) (B : (n : ℕ) → HolzerGenProgram α n)
    (N : ℕ) : HolzerGenProgram (HolzerTupleAlphabet α k) N :=
  if h : ∃ n : ℕ, (n + 2) ^ k = N then
    holzerPackTransport (Classical.choose_spec h)
      (holzerPackProgram a hk (B (Classical.choose h)))
  else holzerPackReject (HolzerTupleAlphabet α k) N

theorem holzerPackFamily_power {α : Type} [Fintype α] {k : ℕ}
    (a : α) (hk : 0 < k) (B : (n : ℕ) → HolzerGenProgram α n) (n : ℕ) :
    holzerPackFamily a hk B ((n + 2) ^ k) = holzerPackProgram a hk (B n) := by
  unfold holzerPackFamily
  have h : ∃ m : ℕ, (m + 2) ^ k = (n + 2) ^ k := ⟨n, rfl⟩
  rw [dif_pos h]
  have aux (m : ℕ) (hm : (m + 2) ^ k = (n + 2) ^ k) :
      holzerPackTransport hm (holzerPackProgram a hk (B m)) =
        holzerPackProgram a hk (B n) := by
    have he := holzerPack_length_injective hk hm
    subst m
    rfl
  exact aux _ _

theorem holzerPackFamily_invalid {α : Type} [Fintype α] {k : ℕ}
    (a : α) (hk : 0 < k) (B : (n : ℕ) → HolzerGenProgram α n) (N : ℕ)
    (h : ¬ ∃ n : ℕ, (n + 2) ^ k = N) :
    holzerPackFamily a hk B N = holzerPackReject (HolzerTupleAlphabet α k) N := by
  unfold holzerPackFamily
  rw [dif_neg h]

private theorem holzerPackSource_at {α : Type}
    (B : (n : ℕ) → HolzerGenProgram α n) (w : List α) {n : ℕ}
    (h : w.length = n) :
    HolzerGenBPAccepts (B w.length) (HolzerGenBPInput w) ↔
      HolzerGenBPAccepts (B n) (fun i => w.get (Fin.cast h.symm i)) := by
  subst n
  rfl

private theorem holzerPackSource_vector {α : Type}
    (B : (n : ℕ) → HolzerGenProgram α n) (L : Set (List α))
    (hL : ∀ w, w ∈ L ↔ HolzerGenBPAccepts (B w.length) (HolzerGenBPInput w))
    {n : ℕ} (y : Fin n → α) :
    List.ofFn y ∈ L ↔ HolzerGenBPAccepts (B n) y := by
  have hl : (List.ofFn y).length = n := List.length_ofFn
  have he : (fun i : Fin n => (List.ofFn y).get (Fin.cast hl.symm i)) = y := by
    funext i
    exact (List.get_ofFn y (Fin.cast hl.symm i)).trans (congrArg y (Fin.ext rfl))
  exact (hL _).trans ((holzerPackSource_at B (List.ofFn y) hl).trans (by rw [he]))

/-- Exact image recognition at every length, including malformed
tuple assignments and lengths outside the positive-power image. -/
theorem holzerPackFamily_vector {α : Type} [Fintype α] {k : ℕ}
    (a : α) (hk : 0 < k) (B : (n : ℕ) → HolzerGenProgram α n) (L : Set (List α))
    (hL : ∀ w, w ∈ L ↔ HolzerGenBPAccepts (B w.length) (HolzerGenBPInput w))
    (N : ℕ) (x : Fin N → HolzerTupleAlphabet α k) :
    List.ofFn x ∈ HolzerPackLanguage k L ↔
      HolzerGenBPAccepts (holzerPackFamily a hk B N) x := by
  by_cases h : ∃ n : ℕ, (n + 2) ^ k = N
  · obtain ⟨n, rfl⟩ := h
    rw [holzerPackFamily_power, holzerPackProgram_accepts,
      holzerPack_image_iff a hk, holzerPackSource_vector B L hL]
  · rw [holzerPackFamily_invalid a hk B N h]
    constructor
    · rintro ⟨w, _hw, he⟩
      have hl : (w.length + 2) ^ k = N := by
        simpa [HolzerPackWord] using congrArg List.length he
      exact (h ⟨w.length, hl⟩).elim
    · intro ha
      exact (holzerPackReject_accepts x ha).elim

private theorem holzerPackWidth_bound {α : Type} [Fintype α] {n k l C : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n)
    (hB : B.width ≤ C * (n + 2) ^ (k * l)) :
    (holzerPackProgram a hk B).width ≤
      (C + Fintype.card (HolzerTapeSym α) + 1) * ((n + 2) ^ k + 2) ^ l := by
  rw [holzerPackProgram_width]
  rw [pow_mul] at hB
  let N := (n + 2) ^ k
  let c := Fintype.card (HolzerTapeSym α)
  change c + B.width + 1 ≤ (C + c + 1) * (N + 2) ^ l
  have hp : N ^ l ≤ (N + 2) ^ l := Nat.pow_le_pow_left (by omega) l
  have hb : B.width ≤ C * (N + 2) ^ l :=
    hB.trans (Nat.mul_le_mul_left C hp)
  have ho : 1 ≤ (N + 2) ^ l := Nat.one_le_pow l (N + 2) (by omega)
  have hc : c + 1 ≤ (c + 1) * (N + 2) ^ l := by
    calc
      c + 1 = (c + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (c + 1) * (N + 2) ^ l := Nat.mul_le_mul_left _ ho
  calc
    c + B.width + 1 ≤ C * (N + 2) ^ l + (c + 1) := by omega
    _ ≤ C * (N + 2) ^ l + (c + 1) * (N + 2) ^ l :=
      Nat.add_le_add le_rfl hc
    _ = (C + c + 1) * (N + 2) ^ l := by ring

private theorem holzerPackDepth_bound {α : Type} [Fintype α] {n k D e : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n)
    (hB : B.depth ≤ D * (n + 1) ^ e) :
    (holzerPackProgram a hk B).depth ≤
      (D + 2 * (k + 1) + 1) * ((n + 2) ^ k + 1) ^ (e + 1) := by
  rw [holzerPackProgram_depth]
  let N := (n + 2) ^ k
  let P := (N + 1) ^ (e + 1)
  change 2 * (n + 2 + N * k) + 1 + B.depth ≤ (D + 2 * (k + 1) + 1) * P
  have hm : n + 2 ≤ N := Nat.le_pow hk
  have hN : N + 1 ≤ P := Nat.le_pow (by omega)
  have hbasis : (n + 1) ^ e ≤ (N + 1) ^ e := Nat.pow_le_pow_left (by omega) e
  have hexp : (N + 1) ^ e ≤ P :=
    Nat.pow_le_pow_of_le (by omega : 1 < N + 1) (by omega : e ≤ e + 1)
  have hb : B.depth ≤ D * P :=
    hB.trans (Nat.mul_le_mul_left D (hbasis.trans hexp))
  have hv : 2 * (n + 2 + N * k) + 1 ≤ (2 * (k + 1) + 1) * P := by
    calc
      2 * (n + 2 + N * k) + 1 ≤ 2 * (N + N * k) + 1 := by omega
      _ = (2 * (k + 1)) * N + 1 := by ring
      _ ≤ (2 * (k + 1)) * (N + 1) + (N + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = (2 * (k + 1) + 1) * (N + 1) := by ring
      _ ≤ (2 * (k + 1) + 1) * P := Nat.mul_le_mul_left _ hN
  calc
    2 * (n + 2 + N * k) + 1 + B.depth ≤ (2 * (k + 1) + 1) * P + D * P :=
      Nat.add_le_add hv hb
    _ = (D + 2 * (k + 1) + 1) * P := by ring

/-- Increasing a positive width exponent preserves membership
(Holzer, Lemma 21). The depth and family are unchanged. -/
theorem holzerGenBPClass_mono {α : Type} {k l : ℕ} {det : Bool}
    (hkl : k ≤ l) : HolzerGenBPClass α k det ⊆ HolzerGenBPClass α l det := by
  intro L hL
  obtain ⟨hf, hn, hk, B, C, D, e, hC, hD, hbd, hLang⟩ := hL
  refine ⟨hf, hn, lt_of_lt_of_le hk hkl, B, C, D, e, hC, hD, ?_, hLang⟩
  intro n
  obtain ⟨hw, hd, ht⟩ := hbd n
  refine ⟨hw.trans ?_, hd, ht⟩
  exact Nat.mul_le_mul_left C (Nat.pow_le_pow_of_le (by omega : 1 < n + 2) hkl)

/-- Holzer, Lemma 20, forward branching-program packing, with exact
image semantics and common width and depth constants for all lengths. -/
theorem holzerGenPacking_forward (α : Type) [Fintype α] [Nonempty α]
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (det : Bool) (L : Set (List α)) :
    L ∈ HolzerGenBPClass α (k * l) det →
      HolzerPackLanguage k L ∈ HolzerGenBPClass (HolzerTupleAlphabet α k) l det := by
  intro hL
  obtain ⟨_hf, _hn, _hkl, B, C, D, e, _hC, _hD, hB, hLang⟩ := hL
  let a : α := Classical.choice (inferInstance : Nonempty α)
  let c := Fintype.card (HolzerTapeSym α)
  let P := holzerPackFamily a hk B
  have hn : Nonempty (HolzerTupleAlphabet α k) := ⟨fun _ => .left⟩
  refine ⟨inferInstance, hn, hl, P, C + c + 1, D + 2 * (k + 1) + 1, e + 1,
    by omega, by omega, ?_, ?_⟩
  · intro N
    change (holzerPackFamily a hk B N).width ≤ _ ∧
      (holzerPackFamily a hk B N).depth ≤ _ ∧
      (det = true → HolzerGenBPDeterministic (holzerPackFamily a hk B N))
    by_cases h : ∃ n : ℕ, (n + 2) ^ k = N
    · obtain ⟨n, rfl⟩ := h
      rw [holzerPackFamily_power]
      exact ⟨holzerPackWidth_bound a hk (B n) (hB n).1,
        holzerPackDepth_bound a hk (B n) (hB n).2.1,
        fun hd => holzerPackProgram_det a hk (B n) ((hB n).2.2 hd)⟩
    · rw [holzerPackFamily_invalid a hk B N h]
      refine ⟨?_, ?_, fun _ => holzerPackReject_det _ N⟩
      · change 1 ≤ (C + c + 1) * (N + 2) ^ l
        exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      · change 0 ≤ (D + 2 * (k + 1) + 1) * (N + 1) ^ (e + 1)
        exact Nat.zero_le _
  · intro w
    change w ∈ HolzerPackLanguage k L ↔
      HolzerGenBPAccepts (holzerPackFamily a hk B w.length) (HolzerGenBPInput w)
    have hp := holzerPackFamily_vector a hk B L hLang w.length (HolzerGenBPInput w)
    change List.ofFn w.get ∈ HolzerPackLanguage k L ↔ _ at hp
    rw [List.ofFn_get] at hp
    exact hp

/-- Holzer, Lemma 21: the forward extra-head packing follows
from exponent monotonicity and k*l+1 ≤ k*(l+1). -/
theorem holzerGenPackingPlus_holds : HolzerGenPackingPlusStatement := by
  intro α _ _ k l hk _hl det L hL
  have hkl : k * l + 1 ≤ k * (l + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact holzerGenPacking_forward α k (l + 1) hk (Nat.succ_pos l) det L
    (holzerGenBPClass_mono hkl hL)

#print axioms holzerPackReject_accepts
#print axioms holzerPackReject_det
#print axioms holzerPackFamily_power
#print axioms holzerPackFamily_invalid
#print axioms holzerPackFamily_vector
#print axioms holzerGenBPClass_mono
#print axioms holzerGenPacking_forward
#print axioms holzerGenPackingPlus_holds

end

end Agafonov.Holzer
