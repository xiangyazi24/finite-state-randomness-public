module
public import Agafonov.Holzer.UnaryAlgLay
@[expose] public section

/-!
# Counted loops for existential register programs (Theorem 17, register layer)

`RT.iterN` runs a body `n` times, driven by a counter register that the body does not touch;
the invariant is indexed by the number of completed iterations.
-/

namespace Agafonov.Holzer

variable {R S : ℕ} {α : Type}

namespace RT

variable {B : ℕ}

/-- Change of the ghost variable. -/
theorem comap {α' : Type} {P Q : ℕ → ℕ → α → RMState R S → Prop} (g : α' → α)
    (h : RT B P Q) : RT B (fun W M a s => P W M (g a) s) (fun W M a s => Q W M (g a) s) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun W M a s hs hp => hc W M (g a) s hs hp⟩

/-- Run a body `n a` times; the counter register `c` holds the number of iterations still to do. -/
theorem iterN (c : Fin R) (n : α → ℕ) (I : ℕ → ℕ → ℕ → α → RMState R S → Prop)
    (hIc : ∀ i W M a s v, I i W M a s → v ≤ n a → I i W M a (s.setReg c v))
    (hbody : RT (α := α × ℕ) B
      (fun W M p s => I p.2 W M p.1 s ∧ s.reg c = n p.1 - p.2 ∧ p.2 < n p.1)
      (fun W M p s => I (p.2 + 1) W M p.1 s ∧ s.reg c = n p.1 - p.2)) :
    RT B (fun W M a s => I 0 W M a s ∧ s.reg c = n a)
      (fun W M a s => I (n a) W M a s ∧ s.reg c = 0) := by
  obtain ⟨cb, hcb⟩ := hbody
  let J : ℕ → ℕ → α → RMState R S → Prop := fun W M a s =>
    ∃ i ≤ n a, I i W M a s ∧ s.reg c = n a - i
  have body' : RT (α := α × ℕ) B
      (fun W M p s => J W M p.1 s ∧ 0 < s.reg c ∧ s.reg c = p.2)
      (fun W M p s => J W M p.1 s ∧ s.reg c < p.2) := by
    refine ⟨.seq cb (.dec c), fun W M p s hs hp => ?_⟩
    obtain ⟨⟨i, hi, hIi, hci⟩, hpos, hmeas⟩ := hp
    have hlt : i < n p.1 := by omega
    obtain ⟨s1, ⟨hI1, hc1⟩, hex⟩ := hcb W M (p.1, i) s hs ⟨hIi, hci, hlt⟩
    have hc1' : s1.reg c = n p.1 - i := hc1
    refine ⟨s1.setReg c (s1.reg c - 1), ⟨⟨i + 1, hlt, hIc _ W M _ _ _ hI1 (by omega), ?_⟩, ?_⟩,
      RMExec.seq hex (RMExec.dec c s1)⟩
    · show Function.update s1.reg c (s1.reg c - 1) c = n p.1 - (i + 1)
      rw [Function.update_self]
      omega
    · show Function.update s1.reg c (s1.reg c - 1) c < p.2
      rw [Function.update_self]
      omega
  have hw := RT.whileNZ (B := B) c J (fun W M a s => s.reg c) body'
  refine mono hw (fun W M a s _ hp => ⟨0, Nat.zero_le _, hp.1, by simpa using hp.2⟩)
    (fun W M a s _ hq => ?_)
  obtain ⟨⟨i, hi, hIi, hci⟩, hz⟩ := hq
  have : i = n a := by omega
  subst this
  exact ⟨hIi, hz⟩

end RT

end Agafonov.Holzer
