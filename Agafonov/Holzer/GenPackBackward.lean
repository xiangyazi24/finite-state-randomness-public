import Agafonov.Holzer.GenPackCompile
import Mathlib.Tactic.Ring

/-!
# Packing: the backward language-class inclusion

Holzer (2002), Lemma 20. The virtual query compiler keeps the
width exponent at k*l. The length-indexed family is selected
at the actual packed length, not an arbitrary tuple-word length.
-/

namespace Agafonov.Holzer

private theorem pack_width_factor (n k l : ℕ) (hk : 0 < k) :
    ((n+2)^k+2)^l ≤ 2^l*(n+2)^(k*l) := by
  have hbase : n+2 ≤ (n+2)^k := by
    calc
      n+2 = (n+2)^1 := (pow_one _).symm
      _ ≤ (n+2)^k := Nat.pow_le_pow_of_le (by omega) hk
  have h : (n+2)^k+2 ≤ 2*(n+2)^k := by omega
  calc
    _ ≤ (2*(n+2)^k)^l := Nat.pow_le_pow_left h _
    _ = _ := by rw [mul_pow,← pow_mul]

private theorem pack_depth_factor (n k e : ℕ) :
    ((n+2)^k+1)^e ≤ (2*2^k)^e*(n+1)^(k*e) := by
  have hpos : 0 < (n+2)^k := Nat.pow_pos (by omega)
  have hbase : (n+2)^k ≤ (2*(n+1))^k :=
    Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at hbase
  have h : (n+2)^k+1 ≤ 2*(n+2)^k := by omega
  calc
    _ ≤ (2*(n+2)^k)^e := Nat.pow_le_pow_left h _
    _ ≤ (2*(2^k*(n+1)^k))^e :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hbase) _
    _ = _ := by rw [← mul_assoc,mul_pow,← pow_mul]

/-- Holzer, Lemma 20, backward direction at the branching-program
level. The source family is queried only on virtual inputs that
are genuine packed words. Its splits remain splits; determinism
and the exact width exponent are preserved. -/
theorem holzerGenPacking_backward (α : Type) [Fintype α] [Nonempty α]
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l) (det : Bool)
    (L : Set (List α))
    (hL : HolzerPackLanguage k L ∈
      HolzerGenBPClass (HolzerTupleAlphabet α k) l det) :
    L ∈ HolzerGenBPClass α (k*l) det := by
  obtain ⟨_,_,_,B,C,D,e,hC,hD,hB,hLang⟩ := hL
  let Q := Fintype.card (Fin k → HolzerVirtualSymbol α)
  have hQ : 0 < Q :=
    Fintype.card_pos_iff.mpr ⟨fun _ => none⟩
  have hlpow : 0 < (2 : ℕ)^l := Nat.pow_pos (by decide)
  have hkp : 0 < (2 : ℕ)^k := Nat.pow_pos (by decide)
  have hepow : 0 < (2*2^k : ℕ)^e :=
    Nat.pow_pos (Nat.mul_pos (by decide) hkp)
  refine ⟨inferInstance,inferInstance,Nat.mul_pos hk hl,
    (fun n => holzerGenVirtualProgram (k := k) (n := n) (B ((n+2)^k))),
    C*2^l*Q,D*(2*2^k)^e*(k+1),k*e,
    Nat.mul_pos (Nat.mul_pos hC hlpow) hQ,
    Nat.mul_pos (Nat.mul_pos hD hepow) (Nat.succ_pos k),?_,?_⟩
  · intro n
    refine ⟨?_,?_,?_⟩
    · rw [holzerGenVirtualProgram_width]
      change (B ((n+2)^k)).width*Q ≤ (C*2^l*Q)*(n+2)^(k*l)
      calc
        _ ≤ (C*((n+2)^k+2)^l)*Q :=
          Nat.mul_le_mul_right Q (hB ((n+2)^k)).1
        _ ≤ (C*(2^l*(n+2)^(k*l)))*Q :=
          Nat.mul_le_mul_right Q
            (Nat.mul_le_mul_left C (pack_width_factor n k l hk))
        _ = _ := by ring
    · rw [holzerGenVirtualProgram_depth]
      calc
        _ ≤ (D*((n+2)^k+1)^e)*(k+1) :=
          Nat.mul_le_mul_right _ (hB ((n+2)^k)).2.1
        _ ≤ (D*((2*2^k)^e*(n+1)^(k*e)))*(k+1) :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left D (pack_depth_factor n k e))
        _ = _ := by ring
    · intro hd
      exact holzerGenVirtualProgram_det (B ((n+2)^k)) ((hB ((n+2)^k)).2.2 hd)
  · intro w
    calc
      w ∈ L ↔ HolzerPackWord k w ∈ HolzerPackLanguage k L :=
        (holzerPack_mem_iff k hk L w).symm
      _ ↔ HolzerGenBPAccepts (B (HolzerPackWord k w).length)
          (HolzerGenBPInput (HolzerPackWord k w)) := hLang _
      _ ↔ HolzerGenBPAccepts (B ((w.length+2)^k))
          (holzerVirtualInput k (HolzerGenBPInput w)) :=
        (holzerVirtualInput_accepts k B w).symm
      _ ↔ HolzerGenBPAccepts (holzerGenVirtualProgram (k := k)
          (n := w.length) (B ((w.length+2)^k))) (HolzerGenBPInput w) :=
        (holzerGenVirtualProgram_accepts (B ((w.length+2)^k))
          (HolzerGenBPInput w)).symm

/-- Holzer, Lemma 20 at the branching-program level, given the
separately proved forward construction including format validation. -/
theorem HolzerGenPackingStatement_of_forward
    (hf : ∀ (α : Type) [Fintype α] [Nonempty α] (k l : ℕ),
      0 < k → 0 < l → ∀ (det : Bool) (L : Set (List α)),
        L ∈ HolzerGenBPClass α (k*l) det →
        HolzerPackLanguage k L ∈
          HolzerGenBPClass (HolzerTupleAlphabet α k) l det) :
    HolzerGenPackingStatement := by
  intro α _ _ k l hk hl det L
  exact ⟨hf α k l hk hl det L,
    holzerGenPacking_backward α k l hk hl det L⟩

end Agafonov.Holzer

#print axioms Agafonov.Holzer.holzerGenPacking_backward
#print axioms Agafonov.Holzer.HolzerGenPackingStatement_of_forward
