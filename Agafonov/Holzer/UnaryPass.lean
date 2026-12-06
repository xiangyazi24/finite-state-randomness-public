module
public import Agafonov.Holzer.UnaryRMRegLib
public import Agafonov.Holzer.UnaryAffPure
@[expose] public section

/-!
# Digit-stream passes over slots (Theorem 17, register layer)

A pass over one or two slots holding `w` base-`B` digits: in every round the low digit of
each slot is popped into a register, a register-only core command runs, and the output digit
register is pushed on top of the slot.  After `w` rounds each slot holds the stream of
output digits (`slotAt_final`).
-/

namespace Agafonov.Holzer

open Finset Aff

variable {R S B W M : ℕ}

local notation "upd" => Function.update

theorem exec_of_eq {c : RMCmd R S} {s t t' : RMState R S} (h : RMExec B W M c s t)
    (e : t = t') : RMExec B W M c s t' := e ▸ h

theorem exec_of_eq_left {c : RMCmd R S} {s s' t : RMState R S} (h : RMExec B W M c s t)
    (e : s = s') : RMExec B W M c s' t := e ▸ h

theorem popLow_exec (j : Fin S) (r : Fin R) (s : RMState R S) (v : ℕ) (hv : s.slot j = v)
    (hW : v % B ≤ W) :
    RMExec B W M (.popLow j r : RMCmd R S) s ⟨upd s.reg r (v % B), upd s.slot j (v / B)⟩ := by
  have h := RMExec.popLow (B := B) (W := W) (M := M) (j := j) (r := r) (s := s) (hv ▸ hW)
  rw [hv] at h
  exact h

/-- Push the number in register `e` onto the top of slot `j`, clearing `e`. -/
def pushDig (j : Fin S) (e : Fin R) : RMCmd R S :=
  .whileNZ e (.seq (.dec e) (.pushTop1 j))

theorem pushDig_exec (j : Fin S) (e : Fin R) :
    ∀ (n : ℕ) (s : RMState R S), s.reg e = n → s.slot j + n * M ≤ B * M →
      RMExec B W M (pushDig j e) s
        ⟨upd s.reg e 0, upd s.slot j (s.slot j + n * M)⟩ := by
  intro n
  induction n with
  | zero =>
    intro s hn _
    have h0 := RMExec.whileNZ_done (B := B) (W := W) (M := M)
      (c := (.seq (.dec e) (.pushTop1 j) : RMCmd R S)) (s := s) hn
    refine exec_of_eq h0 ?_
    apply RMState.ext'
    · exact (upd_zero_of s.reg e hn).symm
    · simp
  | succ n ih =>
    intro s hn hcap
    have hpos : 0 < s.reg e := by omega
    have hmul : (n + 1) * M = n * M + M := by ring
    have hM : s.slot j + M ≤ B * M := by nlinarith
    have h1 : RMExec B W M (.dec e : RMCmd R S) s (s.setReg e (s.reg e - 1)) := RMExec.dec e s
    have h2 : RMExec B W M (.pushTop1 j : RMCmd R S) (s.setReg e (s.reg e - 1))
        ((s.setReg e (s.reg e - 1)).setSlot j (s.slot j + M)) :=
      RMExec.pushTop1 (s := s.setReg e (s.reg e - 1)) (j := j) hM
    have hre : ((s.setReg e (s.reg e - 1)).setSlot j (s.slot j + M)).reg e = n := by
      simp [RMState.setReg, RMState.setSlot, hn]
    have hsl : ((s.setReg e (s.reg e - 1)).setSlot j (s.slot j + M)).slot j = s.slot j + M := by
      simp [RMState.setReg, RMState.setSlot]
    have h3 := ih ((s.setReg e (s.reg e - 1)).setSlot j (s.slot j + M)) hre
      (by rw [hsl]; nlinarith)
    have h4 := RMExec.whileNZ_step hpos (RMExec.seq h1 h2) h3
    refine exec_of_eq h4 ?_
    apply RMState.ext'
    · funext i
      by_cases hi : i = e
      · subst hi; simp [RMState.setReg, RMState.setSlot]
      · simp [RMState.setReg, RMState.setSlot, Function.update_of_ne hi]
    · funext i
      by_cases hi : i = j
      · subst hi
        simp only [RMState.setReg, RMState.setSlot, Function.update_self]
        rw [hmul]; ring_nf
      · simp [RMState.setReg, RMState.setSlot, Function.update_of_ne hi]

theorem countedWhileExec {r : Fin R} {c : RMCmd R S} (n : ℕ) (f : ℕ → RMState R S)
    (hz : (f n).reg r = 0) (hp : ∀ i < n, 0 < (f i).reg r)
    (hs : ∀ i < n, RMExec B W M c (f i) (f (i + 1))) :
    RMExec B W M (.whileNZ r c) (f 0) (f n) := by
  have go : ∀ m i : ℕ, i + m = n → RMExec B W M (.whileNZ r c) (f i) (f n) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      have he : i = n := by omega
      subst he
      exact RMExec.whileNZ_done hz
    | succ m ih =>
      intro i hi
      have hlt : i < n := by omega
      exact RMExec.whileNZ_step (hp i hlt) (hs i hlt) (ih (i + 1) (by omega))
  exact go n 0 (by omega)

/-- One-slot pass: `w` rounds of pop, core, push. -/
def pass1 (j : Fin S) (cnt d e : Fin R) (core : RMCmd R S) : RMCmd R S :=
  .whileNZ cnt (.seq (.dec cnt) (.seq (.popLow j d) (.seq core (pushDig j e))))

theorem pass1_exec (j : Fin S) (cnt d e : Fin R) (core : RMCmd R S)
    {w x : ℕ} (hB : 2 ≤ B) (hw : 0 < w) (hM : M = B ^ (w - 1)) (hx : x < B ^ w)
    (hBW : B ≤ W)
    (ρ : ℕ → Fin R → ℕ) (outs : ℕ → ℕ) (ho : ∀ l, outs l < B)
    (hcnt : ∀ l ≤ w, ρ l cnt = w - l)
    (hstep : ∀ l < w, ∃ y, registerRun B W M core
        (upd (upd (ρ l) cnt (w - (l + 1))) d (dg B x l)) y ∧ y e = outs l ∧
        ρ (l + 1) = upd y e 0)
    (slot : Fin S → ℕ) (hs : slot j = x) :
    RMExec B W M (pass1 j cnt d e core) ⟨ρ 0, slot⟩
      ⟨ρ w, upd slot j (∑ l ∈ range w, outs l * B ^ l)⟩ := by
  have hB0 : 0 < B := by omega
  have hBM : B * M = B ^ w := by
    rw [hM, ← pow_succ']; congr 1; omega
  have hxM : x < B * M := by rw [hBM]; exact hx
  let f : ℕ → RMState R S := fun i => ⟨ρ i, upd slot j (slotAt B M x outs i)⟩
  have hf0 : f 0 = ⟨ρ 0, slot⟩ := by
    show (⟨ρ 0, upd slot j x⟩ : RMState R S) = _
    rw [← hs, Function.update_eq_self]
  have hfw : f w = ⟨ρ w, upd slot j (∑ l ∈ range w, outs l * B ^ l)⟩ := by
    show (⟨ρ w, upd slot j (slotAt B M x outs w)⟩ : RMState R S) = _
    rw [slotAt_final hB0 hw hM outs hx]
  rw [← hf0, ← hfw]
  refine countedWhileExec w f ?_ ?_ ?_
  · show ρ w cnt = 0
    rw [hcnt w le_rfl]; simp
  · intro i hi
    show 0 < ρ i cnt
    rw [hcnt i hi.le]; omega
  · intro l hl
    obtain ⟨y, hy, hye, hρ⟩ := hstep l hl
    have hsl : slotAt B M x outs l < B * M := slotAt_lt hB0 hxM ho l
    have hdig : slotAt B M x outs l % B = dg B x l := slotAt_dig hB0 hw hM outs hl
    have hdigW : dg B x l ≤ W := le_trans (dg_lt hB0 x l).le hBW
    have h1 : RMExec B W M (.dec cnt : RMCmd R S) (f l) ((f l).setReg cnt ((f l).reg cnt - 1)) :=
      RMExec.dec cnt (f l)
    have hpop : RMExec B W M (.popLow j d : RMCmd R S) ((f l).setReg cnt ((f l).reg cnt - 1))
        ((((f l).setReg cnt ((f l).reg cnt - 1)).setSlot j
          (((f l).setReg cnt ((f l).reg cnt - 1)).slot j / B)).setReg d
          (((f l).setReg cnt ((f l).reg cnt - 1)).slot j % B)) := by
      refine RMExec.popLow (s := (f l).setReg cnt ((f l).reg cnt - 1)) (j := j) (r := d) ?_
      show (upd slot j (slotAt B M x outs l)) j % B ≤ W
      simp only [Function.update_self]
      rw [hdig]; exact hdigW
    have hs2 : ((((f l).setReg cnt ((f l).reg cnt - 1)).setSlot j
          (((f l).setReg cnt ((f l).reg cnt - 1)).slot j / B)).setReg d
          (((f l).setReg cnt ((f l).reg cnt - 1)).slot j % B))
        = ⟨upd (upd (ρ l) cnt (w - (l + 1))) d (dg B x l),
           upd slot j (slotAt B M x outs l / B)⟩ := by
      have e1 : ρ l cnt - 1 = w - (l + 1) := by rw [hcnt l hl.le]; omega
      apply RMState.ext'
      · simp only [f, RMState.setReg, RMState.setSlot, Function.update_self, e1, hdig]
      · simp only [f, RMState.setReg, RMState.setSlot, Function.update_idem]
        simp only [Function.update_self]
    rw [hs2] at hpop
    have hcore := hy (upd slot j (slotAt B M x outs l / B))
    have hdiv : slotAt B M x outs l / B < M := Nat.div_lt_of_lt_mul hsl
    have hcap : (⟨y, upd slot j (slotAt B M x outs l / B)⟩ : RMState R S).slot j
        + outs l * M ≤ B * M := by
      show (upd slot j (slotAt B M x outs l / B)) j + outs l * M ≤ B * M
      simp only [Function.update_self]
      have h2 : outs l + 1 ≤ B := ho l
      have h3 := Nat.mul_le_mul_right M h2
      nlinarith
    have hpush := pushDig_exec (B := B) (W := W) (M := M) j e (outs l)
      ⟨y, upd slot j (slotAt B M x outs l / B)⟩ hye hcap
    have hall := RMExec.seq h1 (RMExec.seq hpop (RMExec.seq hcore hpush))
    refine exec_of_eq hall ?_
    show _ = (⟨ρ (l + 1), upd slot j (slotAt B M x outs (l + 1))⟩ : RMState R S)
    rw [hρ]
    apply RMState.ext'
    · rfl
    · show upd (upd slot j (slotAt B M x outs l / B)) j
          ((upd slot j (slotAt B M x outs l / B)) j + outs l * M)
          = upd slot j (slotAt B M x outs (l + 1))
      rw [Function.update_self, Function.update_idem]
      rfl

theorem upd2_collapse (slot : Fin S → ℕ) {j1 j2 : Fin S} (a b c d : ℕ) :
    upd (upd (upd (upd slot j1 a) j2 b) j1 c) j2 d = upd (upd slot j1 c) j2 d := by
  funext i
  by_cases h2 : i = j2
  · subst h2; simp
  · by_cases h1 : i = j1
    · subst h1; simp [h2]
    · simp [h1, h2]

/-- Two-slot pass: `w` rounds of two pops, core, two pushes. -/
def pass2 (j1 j2 : Fin S) (cnt d1 d2 e1 e2 : Fin R) (core : RMCmd R S) : RMCmd R S :=
  .whileNZ cnt (.seq (.dec cnt) (.seq (.popLow j1 d1) (.seq (.popLow j2 d2)
    (.seq core (.seq (pushDig j1 e1) (pushDig j2 e2))))))

theorem round2_exec (j1 j2 : Fin S) (cnt d1 d2 e1 e2 : Fin R) (core : RMCmd R S)
    (hj : j1 ≠ j2) (he : e1 ≠ e2) (hBW : B ≤ W) (hB0 : 0 < B)
    (ρl y : Fin R → ℕ) (slot : Fin S → ℕ) (a1 a2 o1 o2 : ℕ)
    (ha1 : a1 < B * M) (ha2 : a2 < B * M) (ho1 : o1 < B) (ho2 : o2 < B)
    (hy : registerRun B W M core
      (upd (upd (upd ρl cnt (ρl cnt - 1)) d1 (a1 % B)) d2 (a2 % B)) y)
    (hy1 : y e1 = o1) (hy2 : y e2 = o2) :
    RMExec B W M (.seq (.dec cnt) (.seq (.popLow j1 d1) (.seq (.popLow j2 d2)
      (.seq core (.seq (pushDig j1 e1) (pushDig j2 e2))))) : RMCmd R S)
      ⟨ρl, upd (upd slot j1 a1) j2 a2⟩
      ⟨upd (upd y e1 0) e2 0, upd (upd slot j1 (a1 / B + o1 * M)) j2 (a2 / B + o2 * M)⟩ := by
  have hjs : j2 ≠ j1 := hj.symm
  have hW1 : a1 % B ≤ W := le_trans (Nat.mod_lt _ hB0).le hBW
  have hW2 : a2 % B ≤ W := le_trans (Nat.mod_lt _ hB0).le hBW
  have h1 : RMExec B W M (.dec cnt : RMCmd R S) ⟨ρl, upd (upd slot j1 a1) j2 a2⟩
      ⟨upd ρl cnt (ρl cnt - 1), upd (upd slot j1 a1) j2 a2⟩ :=
    RMExec.dec cnt ⟨ρl, upd (upd slot j1 a1) j2 a2⟩
  have hp1 : RMExec B W M (.popLow j1 d1 : RMCmd R S)
      ⟨upd ρl cnt (ρl cnt - 1), upd (upd slot j1 a1) j2 a2⟩
      ⟨upd (upd ρl cnt (ρl cnt - 1)) d1 (a1 % B), upd (upd (upd slot j1 a1) j2 a2) j1 (a1 / B)⟩ :=
    popLow_exec j1 d1 _ a1 (by
      show (upd (upd slot j1 a1) j2 a2) j1 = a1
      rw [Function.update_of_ne hj, Function.update_self]) hW1
  have hp2 : RMExec B W M (.popLow j2 d2 : RMCmd R S)
      ⟨upd (upd ρl cnt (ρl cnt - 1)) d1 (a1 % B), upd (upd (upd slot j1 a1) j2 a2) j1 (a1 / B)⟩
      ⟨upd (upd (upd ρl cnt (ρl cnt - 1)) d1 (a1 % B)) d2 (a2 % B),
        upd (upd (upd (upd slot j1 a1) j2 a2) j1 (a1 / B)) j2 (a2 / B)⟩ :=
    popLow_exec j2 d2 _ a2 (by
      show (upd (upd (upd slot j1 a1) j2 a2) j1 (a1 / B)) j2 = a2
      rw [Function.update_of_ne hjs, Function.update_self]) hW2
  rw [upd2_collapse] at hp2
  have hcore := hy (upd (upd slot j1 (a1 / B)) j2 (a2 / B))
  have hc1 : (⟨y, upd (upd slot j1 (a1 / B)) j2 (a2 / B)⟩ : RMState R S).slot j1
      + o1 * M ≤ B * M := by
    show (upd (upd slot j1 (a1 / B)) j2 (a2 / B)) j1 + o1 * M ≤ B * M
    rw [Function.update_of_ne hj, Function.update_self]
    have hd1 : a1 / B < M := Nat.div_lt_of_lt_mul ha1
    have h3 := Nat.mul_le_mul_right M (show o1 + 1 ≤ B from ho1)
    nlinarith
  have hpu1 := pushDig_exec (B := B) (W := W) (M := M) j1 e1 o1
    ⟨y, upd (upd slot j1 (a1 / B)) j2 (a2 / B)⟩ hy1 hc1
  have hpu1' : RMExec B W M (pushDig j1 e1 : RMCmd R S)
      ⟨y, upd (upd slot j1 (a1 / B)) j2 (a2 / B)⟩
      ⟨upd y e1 0, upd (upd (upd slot j1 (a1 / B)) j2 (a2 / B)) j1 (a1 / B + o1 * M)⟩ := by
    refine exec_of_eq hpu1 ?_
    apply RMState.ext'
    · rfl
    · show upd (upd (upd slot j1 (a1 / B)) j2 (a2 / B)) j1
        ((upd (upd slot j1 (a1 / B)) j2 (a2 / B)) j1 + o1 * M) = _
      rw [Function.update_of_ne hj, Function.update_self]
  have hc2 : (⟨upd y e1 0, upd (upd (upd slot j1 (a1 / B)) j2 (a2 / B)) j1
      (a1 / B + o1 * M)⟩ : RMState R S).slot j2 + o2 * M ≤ B * M := by
    show (upd (upd (upd slot j1 (a1 / B)) j2 (a2 / B)) j1 (a1 / B + o1 * M)) j2 + o2 * M
      ≤ B * M
    rw [Function.update_of_ne hjs, Function.update_self]
    have hd2 : a2 / B < M := Nat.div_lt_of_lt_mul ha2
    have h3 := Nat.mul_le_mul_right M (show o2 + 1 ≤ B from ho2)
    nlinarith
  have hy2' : (⟨upd y e1 0, upd (upd (upd slot j1 (a1 / B)) j2 (a2 / B)) j1
      (a1 / B + o1 * M)⟩ : RMState R S).reg e2 = o2 := by
    show (upd y e1 0) e2 = o2
    rw [Function.update_of_ne he.symm]; exact hy2
  have hpu2 := pushDig_exec (B := B) (W := W) (M := M) j2 e2 o2 _ hy2' hc2
  have hall := RMExec.seq h1 (RMExec.seq hp1 (RMExec.seq hp2
    (RMExec.seq hcore (RMExec.seq hpu1' hpu2))))
  refine exec_of_eq hall ?_
  apply RMState.ext'
  · rfl
  · show upd (upd (upd (upd slot j1 (a1 / B)) j2 (a2 / B)) j1 (a1 / B + o1 * M)) j2
      ((upd (upd (upd slot j1 (a1 / B)) j2 (a2 / B)) j1 (a1 / B + o1 * M)) j2 + o2 * M) = _
    rw [Function.update_of_ne hjs, Function.update_self]
    exact upd2_collapse slot _ _ _ _

theorem pass2_exec (j1 j2 : Fin S) (cnt d1 d2 e1 e2 : Fin R) (core : RMCmd R S)
    {w x1 x2 : ℕ} (hj : j1 ≠ j2) (he : e1 ≠ e2) (hB : 2 ≤ B) (hw : 0 < w)
    (hM : M = B ^ (w - 1)) (hx1 : x1 < B ^ w) (hx2 : x2 < B ^ w) (hBW : B ≤ W)
    (ρ : ℕ → Fin R → ℕ) (o1 o2 : ℕ → ℕ) (ho1 : ∀ l, o1 l < B) (ho2 : ∀ l, o2 l < B)
    (hcnt : ∀ l ≤ w, ρ l cnt = w - l)
    (hstep : ∀ l < w, ∃ y, registerRun B W M core
        (upd (upd (upd (ρ l) cnt (w - (l + 1))) d1 (dg B x1 l)) d2 (dg B x2 l)) y ∧
        y e1 = o1 l ∧ y e2 = o2 l ∧ ρ (l + 1) = upd (upd y e1 0) e2 0)
    (slot : Fin S → ℕ) (hs1 : slot j1 = x1) (hs2 : slot j2 = x2) :
    RMExec B W M (pass2 j1 j2 cnt d1 d2 e1 e2 core) ⟨ρ 0, slot⟩
      ⟨ρ w, upd (upd slot j1 (∑ l ∈ range w, o1 l * B ^ l)) j2
        (∑ l ∈ range w, o2 l * B ^ l)⟩ := by
  have hB0 : 0 < B := by omega
  have hBM : B * M = B ^ w := by
    rw [hM, ← pow_succ']; congr 1; omega
  have hx1M : x1 < B * M := by rw [hBM]; exact hx1
  have hx2M : x2 < B * M := by rw [hBM]; exact hx2
  let f : ℕ → RMState R S := fun i =>
    ⟨ρ i, upd (upd slot j1 (slotAt B M x1 o1 i)) j2 (slotAt B M x2 o2 i)⟩
  have hf0 : f 0 = ⟨ρ 0, slot⟩ := by
    show (⟨ρ 0, upd (upd slot j1 x1) j2 x2⟩ : RMState R S) = _
    congr 1
    funext i
    by_cases h2 : i = j2
    · subst h2; simp [hs2]
    · by_cases h1 : i = j1
      · subst h1; simp [h2, hs1]
      · simp [h1, h2]
  have hfw : f w = ⟨ρ w, upd (upd slot j1 (∑ l ∈ range w, o1 l * B ^ l)) j2
      (∑ l ∈ range w, o2 l * B ^ l)⟩ := by
    show (⟨ρ w, upd (upd slot j1 (slotAt B M x1 o1 w)) j2 (slotAt B M x2 o2 w)⟩
      : RMState R S) = _
    rw [slotAt_final hB0 hw hM o1 hx1, slotAt_final hB0 hw hM o2 hx2]
  rw [← hf0, ← hfw]
  refine countedWhileExec w f ?_ ?_ ?_
  · show ρ w cnt = 0
    rw [hcnt w le_rfl]; simp
  · intro i hi
    show 0 < ρ i cnt
    rw [hcnt i hi.le]; omega
  · intro l hl
    obtain ⟨y, hy, hy1, hy2, hρ⟩ := hstep l hl
    have hs1l : slotAt B M x1 o1 l < B * M := slotAt_lt hB0 hx1M ho1 l
    have hs2l : slotAt B M x2 o2 l < B * M := slotAt_lt hB0 hx2M ho2 l
    have hdig1 : slotAt B M x1 o1 l % B = dg B x1 l := slotAt_dig hB0 hw hM o1 hl
    have hdig2 : slotAt B M x2 o2 l % B = dg B x2 l := slotAt_dig hB0 hw hM o2 hl
    have hcn : ρ l cnt - 1 = w - (l + 1) := by rw [hcnt l hl.le]; omega
    have hy' : registerRun B W M core
        (upd (upd (upd (ρ l) cnt (ρ l cnt - 1)) d1 (slotAt B M x1 o1 l % B)) d2
          (slotAt B M x2 o2 l % B)) y := by
      rw [hcn, hdig1, hdig2]; exact hy
    have hr := round2_exec (B := B) (W := W) (M := M) j1 j2 cnt d1 d2 e1 e2 core hj he hBW hB0
      (ρ l) y slot (slotAt B M x1 o1 l) (slotAt B M x2 o2 l) (o1 l) (o2 l)
      hs1l hs2l (ho1 l) (ho2 l) hy' hy1 hy2
    refine exec_of_eq hr ?_
    show _ = (⟨ρ (l + 1), upd (upd slot j1 (slotAt B M x1 o1 (l + 1))) j2
      (slotAt B M x2 o2 (l + 1))⟩ : RMState R S)
    rw [hρ]
    rfl

end Agafonov.Holzer
