import Agafonov.Holzer.GeneralProgramStatement
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.OfFn

/-!
# Virtual reads of tuple-packed words

Holzer (2002), §5.2 and Lemma 20. The length and component
identities below relate the virtual input to the frozen packing map.
The nested option coding distinguishes the two markers from letters
without requiring a finite enumeration of marked symbols.
-/

namespace Agafonov.Holzer

/-- Holzer, §5.2: the packed length is the number of radix addresses. -/
theorem holzerPack_length {α : Type} (k : ℕ) (w : List α) :
    (HolzerPackWord k w).length = (w.length+2)^k :=
  List.length_ofFn

/-- Holzer, §5.2: a bounded address reads exactly its tuple cell. -/
theorem holzerPack_get {α : Type} (k : ℕ) (w : List α)
    (j : Fin ((w.length+2)^k)) :
    HolzerGenBPInput (HolzerPackWord k w)
      (Fin.cast (holzerPack_length k w).symm j) =
        HolzerPackedCell k w j := by
  change (List.ofFn (HolzerPackedCell k w)).get
    (Fin.cast (holzerPack_length k w).symm j) = _
  exact (List.get_ofFn _ _).trans (congrArg (HolzerPackedCell k w) (Fin.ext rfl))

private theorem pack_base_bound (n k : ℕ) (hk : 0 < k) :
    n+2 ≤ (n+2)^k := by
  calc
    n+2 = (n+2)^1 := (pow_one _).symm
    _ ≤ (n+2)^k := Nat.pow_le_pow_of_le (by omega) hk

private theorem pack_cell_letter {α : Type} (k : ℕ) (hk : 0 < k)
    (w : List α) (i : ℕ) (hi : i < w.length)
    (j : Fin ((w.length+2)^k)) (hj : j.val = i+1) :
    HolzerPackedCell k w j ⟨0,hk⟩ = .letter (w[i]'hi) := by
  have hd : (HolzerPackingDigit (w.length+2)
      (Nat.succ_pos (w.length+1)) j.val 0).val = i+1 := by
    change (j.val / (w.length+2)^0) % (w.length+2) = i+1
    rw [pow_zero,Nat.div_one,hj,Nat.mod_eq_of_lt (by omega)]
  have hl : i+1 ≠ 0 := by omega
  have hr : i+1 ≠ w.length+1 := by omega
  change HolzerRead w (HolzerPackingDigit (w.length+2)
    (Nat.succ_pos (w.length+1)) j.val 0) = _
  have hne : i ≠ w.length := by omega
  simp [HolzerRead,hd,hne]

/-- Holzer, Lemma 20: positive-radix packing is injective, including
the empty word. The length determines the radix; first components
at addresses 1 through n recover the ordinary letters. -/
theorem holzerPack_injective {α : Type} (k : ℕ) (hk : 0 < k) :
    Function.Injective (HolzerPackWord (α := α) k) := by
  intro w v he
  have hpow : (w.length+2)^k = (v.length+2)^k := by
    rw [← holzerPack_length k w,← holzerPack_length k v,he]
  have hb : w.length+2 = v.length+2 :=
    Nat.pow_left_injective (by omega : k ≠ 0) hpow
  have hlen : w.length = v.length := by omega
  apply List.ext_getElem hlen
  intro i hi hj
  have hbw := pack_base_bound w.length k hk
  have hbv := pack_base_bound v.length k hk
  let j : Fin ((w.length+2)^k) := ⟨i+1,by omega⟩
  let r : Fin ((v.length+2)^k) := ⟨i+1,by omega⟩
  have hjw : i+1 < (HolzerPackWord k w).length := by
    rw [holzerPack_length]
    exact j.isLt
  have hjv : i+1 < (HolzerPackWord k v).length := by
    rw [holzerPack_length]
    exact r.isLt
  have hget := congrArg (fun u : List (HolzerTupleAlphabet α k) => u[i+1]?) he
  change (HolzerPackWord k w)[i+1]? = (HolzerPackWord k v)[i+1]? at hget
  rw [getElem?_pos (HolzerPackWord k w) (i+1) hjw,
    getElem?_pos (HolzerPackWord k v) (i+1) hjv] at hget
  have hw : (HolzerPackWord k w)[i+1] = HolzerPackedCell k w j :=
    holzerPack_get k w j
  have hv : (HolzerPackWord k v)[i+1] = HolzerPackedCell k v r :=
    holzerPack_get k v r
  have hcell := Option.some.inj hget
  rw [hw,hv] at hcell
  have hsym := congrFun hcell (⟨0,hk⟩ : Fin k)
  rw [pack_cell_letter k hk w i hi j rfl,
    pack_cell_letter k hk v i hj r rfl] at hsym
  exact HolzerTapeSym.letter.inj hsym

/-- Holzer, Lemma 20: recognition of the exact image on an actual
packed word is equivalent to membership of its original word. -/
theorem holzerPack_mem_iff {α : Type} (k : ℕ) (hk : 0 < k)
    (L : Set (List α)) (w : List α) :
    HolzerPackWord k w ∈ HolzerPackLanguage k L ↔ w ∈ L := by
  constructor
  · rintro ⟨v,hv,he⟩
    have h : v = w := holzerPack_injective k hk he
    subst v
    exact hv
  · intro hw
    exact ⟨w,hw,rfl⟩

/-- Holzer, Lemma 20: a finite buffer symbol, with distinct codes
for Left, Right, and ordinary letters. -/
abbrev HolzerVirtualSymbol (α : Type) := Option (Option α)

/-- Holzer, Lemma 20: decode the two marker codes and letter codes. -/
def holzerVirtualDecode {α : Type} : HolzerVirtualSymbol α → HolzerTapeSym α
  | none => .left
  | some none => .right
  | some (some a) => .letter a

/-- Holzer, Lemma 20: the radix address of a component is a constant
of program generation, not a value stored in a branching-program slot. -/
def holzerVirtualAddress (k n : ℕ) (j : Fin ((n+2)^k))
    (i : Fin k) : Fin (n+2) :=
  HolzerPackingDigit (n+2) (Nat.succ_pos (n+1)) j.val i.val

/-- Holzer, Lemma 20: a virtual component code reads one real
variable or returns a marker without querying the word. -/
def holzerVirtualRead {α : Type} {n : ℕ} (x : Fin n → α)
    (p : Fin (n+2)) : HolzerVirtualSymbol α :=
  if h : 0 < p.val ∧ p.val < n+1 then
    some (some (x ⟨p.val-1,by omega⟩))
  else if p.val = 0 then none else some none

/-- Holzer, Lemma 20: decode a virtual component read on a word. -/
theorem holzerVirtualRead_word {α : Type} (w : List α)
    (p : Fin (w.length+2)) :
    holzerVirtualDecode (holzerVirtualRead (HolzerGenBPInput w) p) =
      HolzerRead w p := by
  have hb := p.isLt
  by_cases hl : p.val = 0
  · simp [holzerVirtualRead,holzerVirtualDecode,HolzerRead,hl]
  · by_cases hr : p.val = w.length+1
    · simp [holzerVirtualRead,holzerVirtualDecode,HolzerRead,hr]
    · have hp : 0 < p.val ∧ p.val < w.length+1 := by omega
      simp [holzerVirtualRead,holzerVirtualDecode,HolzerGenBPInput,
        HolzerRead,hl,hr,hp]

/-- Holzer, Lemma 20: the virtual packed input on an arbitrary
assignment of the ordinary input variables. -/
def holzerVirtualInput {α : Type} (k : ℕ) {n : ℕ} (x : Fin n → α) :
    Fin ((n+2)^k) → HolzerTupleAlphabet α k :=
  fun j i => holzerVirtualDecode (holzerVirtualRead x (holzerVirtualAddress k n j i))

/-- Holzer, Lemma 20: virtual tuple letters agree with the actual
packed word. This identity also applies when n=0. -/
theorem holzerVirtualInput_word {α : Type} (k : ℕ) (w : List α)
    (j : Fin ((w.length+2)^k)) :
    holzerVirtualInput k (HolzerGenBPInput w) j = HolzerPackedCell k w j := by
  funext i
  exact holzerVirtualRead_word w (holzerVirtualAddress k w.length j i)

private theorem pack_family_cast {β : Type}
    (B : (n : ℕ) → HolzerGenProgram β n) (u : List β) (N : ℕ)
    (h : u.length = N) (x : Fin N → β)
    (hx : ∀ j, HolzerGenBPInput u (Fin.cast h.symm j) = x j) :
    HolzerGenBPAccepts (B N) x ↔
      HolzerGenBPAccepts (B u.length) (HolzerGenBPInput u) := by
  subst N
  have he : HolzerGenBPInput u = x := funext hx
  rw [he]

/-- Holzer, Lemma 20: acceptance of the virtual tuple input equals
acceptance of the actual tuple word, with the dependent length
transport isolated from the program simulation. -/
theorem holzerVirtualInput_accepts {α : Type} (k : ℕ)
    (B : (n : ℕ) → HolzerGenProgram (HolzerTupleAlphabet α k) n)
    (w : List α) :
    HolzerGenBPAccepts (B ((w.length+2)^k))
      (holzerVirtualInput k (HolzerGenBPInput w)) ↔
    HolzerGenBPAccepts (B (HolzerPackWord k w).length)
      (HolzerGenBPInput (HolzerPackWord k w)) := by
  apply pack_family_cast B (HolzerPackWord k w) _ (holzerPack_length k w)
  intro j
  exact (holzerPack_get k w j).trans (holzerVirtualInput_word k w j).symm

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerPack_length
#print axioms Agafonov.Holzer.holzerPack_get
#print axioms Agafonov.Holzer.holzerPack_injective
#print axioms Agafonov.Holzer.holzerPack_mem_iff
#print axioms Agafonov.Holzer.holzerVirtualRead_word
#print axioms Agafonov.Holzer.holzerVirtualInput_word
#print axioms Agafonov.Holzer.holzerVirtualInput_accepts
