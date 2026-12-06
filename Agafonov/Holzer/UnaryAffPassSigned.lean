module
public import Agafonov.Holzer.UnaryRMAsg
public import Agafonov.Holzer.UnaryAffSigned
public import Agafonov.Holzer.UnaryPass
@[expose] public section

/-!
# Signed affine pass (Theorem 17, register layer)

A two-slot pass computing `x1 := x1 + (ap - am) * x2 + (c0 - K)` digit by digit, with the
carry kept in a register with offset `K`.  Registers `L 0 .. L 6` are
`cnt, d1, d2, e1, e2, c, t`.
-/


namespace Agafonov.Holzer

open Finset Aff

variable {R S B W M : ℕ}

local notation "upd" => Function.update

def sgT (L : Fin 7 ↪ Fin R) (B K ap am : ℕ) : Ex R :=
  .sub (.add (.add (.add (.reg (L 1)) (.mul (.const ap) (.reg (L 2)))) (.reg (L 5)))
    (.const (K * B))) (.add (.const K) (.mul (.const am) (.reg (L 2))))

def sgCore (L : Fin 7 ↪ Fin R) (B K ap am : ℕ) : List (Fin R × Ex R) :=
  [(L 6, sgT L B K ap am), (L 3, .mod (.reg (L 6)) (.const B)),
    (L 5, .div (.reg (L 6)) (.const B)), (L 4, .reg (L 2))]

theorem sgCore_eval (L : Fin 7 ↪ Fin R) (B K ap am : ℕ) (X : Fin R → ℕ) :
    asgRun (sgCore L B K ap am) X (L 3) =
      (X (L 1) + ap * X (L 2) + X (L 5) + K * B - (K + am * X (L 2))) % B ∧
    asgRun (sgCore L B K ap am) X (L 5) =
      (X (L 1) + ap * X (L 2) + X (L 5) + K * B - (K + am * X (L 2))) / B ∧
    asgRun (sgCore L B K ap am) X (L 4) = X (L 2) ∧
    ∀ r, r ≠ L 3 → r ≠ L 4 → r ≠ L 5 → r ≠ L 6 →
      asgRun (sgCore L B K ap am) X r = X r := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sgCore, asgRun, sgT, Ex.eval]
  · simp [sgCore, asgRun, sgT, Ex.eval]
  · simp [sgCore, asgRun, sgT, Ex.eval]
  · intro r h3 h4 h5 h6
    simp [sgCore, asgRun, sgT, Ex.eval, h3, h4, h5, h6]

theorem sgCore_ok (L : Fin 7 ↪ Fin R) (B K ap am : ℕ) (X : Fin R → ℕ) (hB : 0 < B)
    (hcap : B + ap * B + 2 * K + K * B ≤ W) (ha : X (L 1) < B) (hb : X (L 2) < B)
    (hc : X (L 5) ≤ 2 * K) (hK : am ≤ K) :
    asgOk W (sgCore L B K ap am) X := by
  have h1 := Nat.mul_le_mul_left ap hb.le
  have h2 : am * X (L 2) ≤ K * B :=
    le_trans (Nat.mul_le_mul_left am hb.le) (Nat.mul_le_mul_right B hK)
  have h3 : ap ≤ ap * B := Nat.le_mul_of_pos_right ap hB
  have h4 : K ≤ K * B := Nat.le_mul_of_pos_right K hB
  simp [sgCore, asgOk, Ex.ok, Ex.eval, sgT]
  omega

theorem sgCore_good (E : Env R) (L : Fin 7 ↪ Fin R) (hpl : ∀ i, E.Plain (L i))
    (hD : 6 ≤ E.D) (B K ap am : ℕ) : AsgGood E (sgCore L B K ap am) := by
  have hr : ∀ e : Ex R, (∀ r ∈ e.regs, ∃ i, r = L i) → E.RegsOk e := fun e h r hr => by
    obtain ⟨i, rfl⟩ := h r hr
    exact hpl i
  intro p hp
  simp only [sgCore, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine ⟨hr _ ?_, ?_, (hpl 6).1, (hpl 6).2.1, (hpl 6).2.2⟩
    · intro r h
      simp [Ex.regs, sgT] at h
      rcases h with h | h | h | h <;> exact ⟨_, h⟩
    · simp [Ex.dep, sgT]; omega
  · refine ⟨hr _ ?_, ?_, (hpl 3).1, (hpl 3).2.1, (hpl 3).2.2⟩
    · intro r h
      simp [Ex.regs] at h
      exact ⟨_, h⟩
    · simp [Ex.dep]; omega
  · refine ⟨hr _ ?_, ?_, (hpl 5).1, (hpl 5).2.1, (hpl 5).2.2⟩
    · intro r h
      simp [Ex.regs] at h
      exact ⟨_, h⟩
    · simp [Ex.dep]; omega
  · refine ⟨hr _ ?_, ?_, (hpl 4).1, (hpl 4).2.1, (hpl 4).2.2⟩
    · intro r h
      simp [Ex.regs] at h
      exact ⟨_, h⟩
    · simp [Ex.dep]; omega

def sgS (L : Fin 7 ↪ Fin R) (B w x1 x2 l : ℕ) (ρ : Fin R → ℕ) : Fin R → ℕ :=
  upd (upd (upd ρ (L 0) (w - (l + 1))) (L 1) (dg B x1 l)) (L 2) (dg B x2 l)

def sgRho (L : Fin 7 ↪ Fin R) (B K ap am w x1 x2 : ℕ) (ρ0 : Fin R → ℕ) : ℕ → Fin R → ℕ
  | 0 => ρ0
  | l + 1 => upd (upd (asgRun (sgCore L B K ap am)
      (sgS L B w x1 x2 l (sgRho L B K ap am w x1 x2 ρ0 l))) (L 3) 0) (L 4) 0

theorem sgS_vals (L : Fin 7 ↪ Fin R) (B w x1 x2 l : ℕ) (ρ : Fin R → ℕ) :
    sgS L B w x1 x2 l ρ (L 0) = w - (l + 1) ∧ sgS L B w x1 x2 l ρ (L 1) = dg B x1 l ∧
    sgS L B w x1 x2 l ρ (L 2) = dg B x2 l ∧ sgS L B w x1 x2 l ρ (L 5) = ρ (L 5) ∧
    ∀ r, r ≠ L 0 → r ≠ L 1 → r ≠ L 2 → sgS L B w x1 x2 l ρ r = ρ r := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [sgS]
  · simp [sgS]
  · simp [sgS]
  · simp [sgS]
  · intro r h0 h1 h2
    simp [sgS, h0, h1, h2]

theorem sgRho_inv (L : Fin 7 ↪ Fin R) (B K ap am c0 w x1 x2 : ℕ) (_hB : 2 ≤ B)
    (_hK : am ≤ K) (_hKa : ap ≤ K) (_hz : ap * am = 0) (_hc0 : c0 ≤ 2 * K)
    (ρ0 : Fin R → ℕ) (hcnt : ρ0 (L 0) = w) (hcc : ρ0 (L 5) = c0) :
    ∀ l, l ≤ w →
      (∀ r, (∀ i, r ≠ L i) → sgRho L B K ap am w x1 x2 ρ0 l r = ρ0 r) ∧
      sgRho L B K ap am w x1 x2 ρ0 l (L 5) = sgC B K ap am c0 x1 x2 l ∧
      sgRho L B K ap am w x1 x2 ρ0 l (L 0) = w - l := by
  intro l
  induction l with
  | zero =>
    intro _
    exact ⟨fun _ _ => rfl, by simpa [sgRho, sgC] using hcc, by simpa [sgRho] using hcnt⟩
  | succ l ih =>
    intro hl
    obtain ⟨ihf, ih5, ih0⟩ := ih (by omega)
    obtain ⟨s0, s1, s2, s5, sf⟩ := sgS_vals L B w x1 x2 l (sgRho L B K ap am w x1 x2 ρ0 l)
    obtain ⟨e3, e5, e4, ef⟩ := sgCore_eval L B K ap am
      (sgS L B w x1 x2 l (sgRho L B K ap am w x1 x2 ρ0 l))
    rw [s1, s2, s5, ih5] at e5
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      have := ef r (hr 3) (hr 4) (hr 5) (hr 6)
      simp only [sgRho]
      rw [Function.update_of_ne (hr 4), Function.update_of_ne (hr 3), this,
        sf r (hr 0) (hr 1) (hr 2)]
      exact ihf r hr
    · simp only [sgRho]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp), e5]
      simp [sgC, sgE]
    · simp only [sgRho]
      rw [Function.update_of_ne (by simp), Function.update_of_ne (by simp),
        ef (L 0) (by simp) (by simp) (by simp) (by simp), s0]

theorem sgPass_exec (E : Env R) (L : Fin 7 ↪ Fin R) (hpl : ∀ i, E.Plain (L i))
    (hD : 6 ≤ E.D) (j1 j2 : Fin S) (hj : j1 ≠ j2) {w x1 x2 : ℕ} (K ap am c0 : ℕ)
    (hB : 2 ≤ B) (hw : 0 < w) (hM : M = B ^ (w - 1)) (hx1 : x1 < B ^ w) (hx2 : x2 < B ^ w)
    (hK : am ≤ K) (hKa : ap ≤ K) (hz : ap * am = 0) (hc0 : c0 ≤ 2 * K)
    (hcap : B + ap * B + 2 * K + K * B ≤ W)
    (hlo : am * x2 + K ≤ x1 + ap * x2 + c0) (hhi : x1 + ap * x2 + c0 < am * x2 + K + B ^ w)
    (ρ0 : Fin R → ℕ) (hc : Ex.Clean E 0 ρ0) (hcnt : ρ0 (L 0) = w) (hcc : ρ0 (L 5) = c0)
    (slot : Fin S → ℕ) (hs1 : slot j1 = x1) (hs2 : slot j2 = x2) :
    ∃ (X : ℕ) (ρf : Fin R → ℕ), X < B ^ w ∧ X + am * x2 + K = x1 + ap * x2 + c0 ∧
      ρf (L 5) = K ∧ ρf (L 0) = 0 ∧ ρf (L 3) = 0 ∧ ρf (L 4) = 0 ∧
      (∀ r, (∀ i, r ≠ L i) → ρf r = ρ0 r) ∧
      RMExec B W M (pass2 j1 j2 (L 0) (L 1) (L 2) (L 3) (L 4)
        (asgCmd E (sgCore L B K ap am)) : RMCmd R S) ⟨ρ0, slot⟩
        ⟨ρf, upd (upd slot j1 X) j2 x2⟩ := by
  have hB0 : 0 < B := by omega
  have hBW : B ≤ W := by omega
  have hinv := sgRho_inv L B K ap am c0 w x1 x2 hB hK hKa hz hc0 ρ0 hcnt hcc
  have hle := sg_le hB hK hKa hz hc0 x1 x2
  have hfin := sg_final (w := w) hB0 hK hx2 hx1 hlo hhi
  have hcl : ∀ l, l ≤ w → Ex.Clean E 0 (sgRho L B K ap am w x1 x2 ρ0 l) := by
    intro l hl
    have fr := (hinv l hl).1
    refine ⟨?_, ?_, ?_⟩
    · rw [fr _ (fun i => (hpl i).2.1.symm)]; exact hc.1
    · rw [fr _ (fun i => (hpl i).2.2.symm)]; exact hc.2.1
    · intro j _ hj
      rw [fr _ (fun i => (hpl i).1 j hj)]; exact hc.2.2 j (Nat.zero_le j) hj
  have hstep : ∀ l < w, ∃ y, registerRun B W M (asgCmd E (sgCore L B K ap am) : RMCmd R S)
      (upd (upd (upd (sgRho L B K ap am w x1 x2 ρ0 l) (L 0) (w - (l + 1))) (L 1) (dg B x1 l))
        (L 2) (dg B x2 l)) y ∧
      y (L 3) = sgD B K ap am c0 x1 x2 l ∧ y (L 4) = dg B x2 l ∧
      sgRho L B K ap am w x1 x2 ρ0 (l + 1) = upd (upd y (L 3) 0) (L 4) 0 := by
    intro l hl
    obtain ⟨_, ih5, _⟩ := hinv l hl.le
    obtain ⟨s0, s1, s2, s5, sf⟩ := sgS_vals L B w x1 x2 l (sgRho L B K ap am w x1 x2 ρ0 l)
    obtain ⟨e3, e5, e4, ef⟩ := sgCore_eval L B K ap am
      (sgS L B w x1 x2 l (sgRho L B K ap am w x1 x2 ρ0 l))
    have hS : Ex.Clean E 0 (sgS L B w x1 x2 l (sgRho L B K ap am w x1 x2 ρ0 l)) := by
      unfold sgS
      refine Agafonov.Holzer.Clean.upd_other (Agafonov.Holzer.Clean.upd_other
        (Agafonov.Holzer.Clean.upd_other (hcl l hl.le) (hpl 0).1 (hpl 0).2.1 (hpl 0).2.2 _)
        (hpl 1).1 (hpl 1).2.1 (hpl 1).2.2 _) (hpl 2).1 (hpl 2).2.1 (hpl 2).2.2 _
    have hok := sgCore_ok (W := W) L B K ap am
      (sgS L B w x1 x2 l (sgRho L B K ap am w x1 x2 ρ0 l)) hB0 hcap
      (by rw [s1]; exact dg_lt hB0 _ _) (by rw [s2]; exact dg_lt hB0 _ _)
      (by rw [s5, ih5]; exact hle l) hK
    refine ⟨_, asg_run (B := B) (M := M) (S := S) E _ _ (sgCore_good E L hpl hD B K ap am) hS hok,
      ?_, ?_, rfl⟩
    · show asgRun (sgCore L B K ap am)
        (sgS L B w x1 x2 l (sgRho L B K ap am w x1 x2 ρ0 l)) (L 3) = _
      rw [e3, s1, s2, s5, ih5]
      simp [sgD, sgE]
    · show asgRun (sgCore L B K ap am)
        (sgS L B w x1 x2 l (sgRho L B K ap am w x1 x2 ρ0 l)) (L 4) = _
      rw [e4, s2]
  have hex := pass2_exec (B := B) (W := W) (M := M) j1 j2 (L 0) (L 1) (L 2) (L 3) (L 4)
    (asgCmd E (sgCore L B K ap am)) hj (by simp) hB hw hM hx1 hx2 hBW
    (sgRho L B K ap am w x1 x2 ρ0) (fun l => sgD B K ap am c0 x1 x2 l) (fun l => dg B x2 l)
    (fun l => sgD_lt hB0 K ap am c0 x1 x2 l) (fun l => dg_lt hB0 x2 l)
    (fun l hl => (hinv l hl).2.2) hstep slot hs1 hs2
  have hsum : ∑ l ∈ range w, dg B x2 l * B ^ l = x2 := by
    rw [sum_dg, Nat.mod_eq_of_lt hx2]
  rw [hsum] at hex
  obtain ⟨l, rfl⟩ : ∃ l, w = l + 1 := ⟨w - 1, by omega⟩
  obtain ⟨hf, h5, h0⟩ := hinv (l + 1) le_rfl
  refine ⟨_, _, ?_, hfin.2, ?_, ?_, ?_, ?_, hf, hex⟩
  · exact sum_digits_lt hB0 (fun l => sgD_lt hB0 K ap am c0 x1 x2 l) _
  · rw [h5]; exact hfin.1
  · rw [h0]; simp
  · obtain ⟨y, _, _, _, hy⟩ := hstep l (by omega)
    rw [hy]
    simp
  · obtain ⟨y, _, _, _, hy⟩ := hstep l (by omega)
    rw [hy]
    simp

end Agafonov.Holzer
