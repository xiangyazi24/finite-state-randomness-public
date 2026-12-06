module
public import Agafonov.Holzer.UnaryAlgWinPair
public import Agafonov.Holzer.UnaryAlgJumpSt
@[expose] public section

/-!
# Selecting a checkpoint winner (Theorem 17, upper bound)

Physical locations `0, …, n - 1` hold the original positions in the slots. Location `n`
is the virtual anchor, read through `rE` and `rAl`. The existing `rHd` array maps locations
to head indices. The orbit pass supplies `rDp` and `rDn` indexed by head, with signed
difference `hdr`. The comparison
computes the differences of cross products from these positions and drifts. It needs no
stored `hV` values and preserves all slots.

Register 65 holds the winning head index, 66 its location, and 67 the no-drift flag.
Registers 33–38, 40–51 and 62–64 are comparison scratch. The block clears 33–38 and
62–64 on return. The existing switch flag `rFl`
is zero on entry and on return. A tie keeps the incumbent. If all drifts vanish, the flag
is one, the location is the sentinel `n + 1`, and the head index is zero.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Sim

variable {n : ℕ}

/-- The selected head index. -/
abbrev rWinHead (n : ℕ) : Fin (Rn n) := rg n 65

/-- The winning location, with `n + 1` reserved for absence of a winner. -/
abbrev rWinLoc (n : ℕ) : Fin (Rn n) := rg n 66

/-- One if every head is stationary, zero if a winning head was found. -/
abbrev rWinNone (n : ℕ) : Fin (Rn n) := rg n 67

/-- The registers that the winner block may change. -/
def WinClobber (r : Fin (Rn n)) : Prop :=
  (33 ≤ r.val ∧ r.val ≤ 38) ∨ (40 ≤ r.val ∧ r.val ≤ 51) ∨ (62 ≤ r.val ∧ r.val ≤ 67)

/-- A physical slot, or the virtual anchor at the last location. -/
def winSite (j : Fin (n + 1)) : Option (Fin n) :=
  Fin.lastCases none some j

/-- The entry machine, geometry, width and register state of a checkpoint. -/
structure WinInput (n : ℕ) where
  tab : Tab (n + 1)
  st : St n
  width : ℕ
  entry : RMState (Rn n) n

private noncomputable def winDrift (a : WinInput n) (h : Fin (n + 1)) : ℤ :=
  hdr a.tab a.st.s h

private noncomputable def atDrift (a : WinInput n) (j : Fin (n + 1)) : ℤ :=
  winDrift a (a.st.f.symm j)

private noncomputable def atDist (N : ℕ) (a : WinInput n) (j : Fin (n + 1)) : ℕ :=
  hV N a.tab.q (atDrift a j) (a.st.lp N j)

private theorem winSite_inj : Function.Injective (winSite (n := n)) := by
  intro i j h
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [winSite, Fin.lastCases_last, Fin.lastCases_castSucc, Option.some.injEq,
      reduceCtorEq] at h
  · rfl
  · rw [h]

/-- Entry contents and bounds. The far-from-both-markers condition gives the exact,
untruncated affine distance. The cap applies only to comparisons of distinct drifting heads. -/
structure WinPre (B W M : ℕ) (a : WinInput n) : Prop where
  clean : Ex.Clean (registerEnv n) 0 a.entry.reg
  flag : a.entry.reg (rFl n) = 0
  base : 2 ≤ B
  width : 0 < a.width
  modulus : M = B ^ (a.width - 1)
  widthReg : a.entry.reg (rWd n) = a.width
  switchCap : n + 2 ≤ W
  qReg : a.entry.reg (rQ n) = a.tab.q
  offset : a.entry.reg (rE n) = a.st.e
  side : a.entry.reg (rAl n) = if a.st.α then 1 else 0
  head : ∀ j : Fin (n + 1), a.entry.reg (rHd n j.val) = (a.st.f.symm j).val
  drift : ∀ h : Fin (n + 1), (a.entry.reg (rDp n h.val) : ℤ) - a.entry.reg (rDn n h.val) =
    hdr a.tab a.st.s h
  slots : ∀ j : Fin n, a.entry.slot j = a.st.xs j
  far : ∀ j : Fin (n + 1), a.tab.q + 1 ≤ a.st.lp (B * M) j ∧
    a.tab.q + 1 ≤ B * M - a.st.lp (B * M) j
  capacity : ∀ i j : Fin (n + 1), i ≠ j →
    hdr a.tab a.st.s (a.st.f.symm i) ≠ 0 → hdr a.tab a.st.s (a.st.f.symm j) ≠ 0 →
    winPairCap B a.tab.q a.st.e (hdr a.tab a.st.s (a.st.f.symm i)).natAbs
      (hdr a.tab a.st.s (a.st.f.symm j)).natAbs (winSite i).isSome (winSite j).isSome ≤ W

/-- The winner block preserves the source positions, inputs and all other framed registers. -/
structure WinFrame (a : WinInput n) (s : RMState (Rn n) n) : Prop where
  clean : Ex.Clean (registerEnv n) 0 s.reg
  slots : s.slot = a.entry.slot
  regs : ∀ r, ¬ WinClobber r → s.reg r = a.entry.reg r

/-- Flag and head-index postcondition of the winner block. -/
def WinPost (N : ℕ) (a : WinInput n) (s : RMState (Rn n) n) : Prop :=
  WinFrame a s ∧
    ((s.reg (rWinNone n) = 1 ∧ s.reg (rWinLoc n) = n + 1 ∧ s.reg (rWinHead n) = 0 ∧
        ∀ h, hdr a.tab a.st.s h = 0) ∨
      (s.reg (rWinNone n) = 0 ∧ ∃ h : Fin (n + 1),
        s.reg (rWinHead n) = h.val ∧ s.reg (rWinLoc n) = (a.st.f h).val ∧
        IsWin N a.tab a.st h))

private def Ready (B W M : ℕ) (a : WinInput n) (s : RMState (Rn n) n) : Prop :=
  WinPre B W M a ∧ WinFrame a s

private theorem keepRg {i : ℕ} (hi : i < Rn n)
    (ha : i < 33 ∨ 38 < i) (hb : i < 40 ∨ 51 < i) (hc : i < 62 ∨ 67 < i) :
    ¬ WinClobber (rg n i) := by
  unfold WinClobber
  rw [rg_val hi]
  omega

private theorem keepScalar {i : ℕ} (hi : i < 33) : ¬ WinClobber (rg n i) :=
  keepRg (rn_lt n (by omega)) (Or.inl hi) (Or.inl (by omega)) (Or.inl (by omega))

private theorem keepArray (h : Fin (n + 1)) {c : ℕ} (hc : c < 8) :
    ¬ WinClobber (rg n (80 + 8 * h.val + c)) := by
  have := h.isLt
  exact keepRg (by change 80 + 8 * h.val + c < 80 + 8 * (n + 1); omega)
    (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))

private theorem clobberPair {r : Fin (Rn n)} (h : WinPairWrites n r) : WinClobber r := by
  rcases h with h | rfl | ⟨i, rfl⟩
  · unfold WinPairStage at h
    unfold WinClobber
    omega
  · exact Or.inr (Or.inr (by rw [rg_val (by omega)]; omega))
  · exact Or.inr (Or.inl (by rw [Lr_def, rg_val (by have := i.isLt; omega)]; have := i.isLt; omega))

private theorem frameWrite {a : WinInput n} {s : RMState (Rn n) n} (h : WinFrame a s)
    {r : Fin (Rn n)} (hp : (registerEnv n).Plain r) (hc : WinClobber r) (v : ℕ) :
    WinFrame a (s.setReg r v) := by
  refine ⟨clean_updP h.clean hp v, h.slots, fun i hi => ?_⟩
  have hne : i ≠ r := fun he => hi (by rw [he]; exact hc)
  exact (Function.update_of_ne hne _ _).trans (h.regs i hi)

private theorem frameSet {a : WinInput n} {s : RMState (Rn n) n} (h : WinFrame a s)
    {i : ℕ} (hi : 65 ≤ i ∧ i ≤ 67) (v : ℕ) : WinFrame a (s.setReg (rg n i) v) :=
  frameWrite h (plain_ge (by omega) (by omega))
    (Or.inr (Or.inr (by rw [rg_val (by omega)]; omega))) v

private theorem regSetKeep (s : RMState (Rn n) n) {i j : ℕ}
    (hi : i < 80) (hj : j < 80) (hij : i ≠ j) (v : ℕ) :
    (s.setReg (rg n j) v).reg (rg n i) = s.reg (rg n i) :=
  Function.update_of_ne (rg_ne (by omega) (by omega) hij) _ _

private theorem setWin {B : ℕ} {P Q : ℕ → ℕ → WinInput n → RMState (Rn n) n → Prop}
    (i v : ℕ) (hi : 65 ≤ i ∧ i ≤ 67)
    (h : ∀ W M a s, P W M a s → Ready B W M a s)
    (hv : ∀ W M a s, P W M a s → v ≤ W)
    (hq : ∀ W M a s, P W M a s → Q W M a (s.setReg (rg n i) v)) : RT B P Q := by
  have hd : (registerEnv n).Plain (rg n i) := plain_ge (by omega) (by omega)
  refine RT.assign (registerEnv n) (rg n i) (.const v)
    (by intro r hr; simp [Ex.regs] at hr) (by simp [Ex.dep, envR_D]) hd.1
    (fun W M a s _ hp => ⟨(h W M a s hp).2.clean, hv W M a s hp⟩) ?_
  exact fun W M a s _ hp => hq W M a s hp

private theorem winSwitch {B : ℕ} {P Q : ℕ → ℕ → WinInput n → RMState (Rn n) n → Prop}
    (r : Fin (Rn n)) (K : ℕ) (hk : K ≤ n + 2) (hp : (registerEnv n).Plain r) (hn : rFl n ≠ r)
    (h : ∀ W M a s, P W M a s → Ready B W M a s)
    (branches : ∀ i < K, RT B (fun W M a s => P W M a s ∧ s.reg r = i) Q) :
    RT B (fun W M a s => P W M a s ∧ s.reg r < K) Q :=
  RT.switch0 (registerEnv n) (rFl n) r K
    (fun W M a s _ hP => hk.trans (h W M a s hP).1.switchCap)
    hp (plain_fl n) hn (by rw [envR_D]; omega)
    (fun W M a s _ hP => (h W M a s hP).2.clean)
    (fun W M a s _ hP => ((h W M a s hP).2.regs _ (keepScalar (by omega))).trans
      (h W M a s hP).1.flag)
    branches

private theorem atHead {B W M : ℕ} {a : WinInput n} {s : RMState (Rn n) n}
    (h : Ready B W M a s) (j : Fin (n + 1)) :
    s.reg (rHd n j.val) = (a.st.f.symm j).val :=
  (h.2.regs _ (keepArray j (c := 1) (by omega))).trans (h.1.head j)

private theorem headSwitch {B : ℕ} {P Q : ℕ → ℕ → WinInput n → RMState (Rn n) n → Prop}
    (j : Fin (n + 1)) (h : ∀ W M a s, P W M a s → Ready B W M a s)
    (branches : ∀ i : Fin (n + 1),
      RT B (fun W M a s => P W M a s ∧ a.st.f.symm j = i) Q) : RT B P Q := by
  have hj := j.isLt
  refine RT.mono (winSwitch (rHd n j.val) (n + 1) (by omega)
    (plain_arr (h := j.val) (c := 1) (by omega) (by omega))
    (rg_ne (by omega) (by omega) (by omega)) h ?_) ?_
    (fun _ _ _ _ _ hq => hq)
  · intro i hi
    refine RT.mono (branches ⟨i, hi⟩) (fun W M a s _ hp => ⟨hp.1, Fin.ext ?_⟩)
      (fun _ _ _ _ _ hq => hq)
    exact (atHead (h W M a s hp.1) j).symm.trans hp.2
  · intro W M a s _ hp
    exact ⟨hp, (atHead (h W M a s hp) j).symm ▸ (a.st.f.symm j).isLt⟩

private def magExpr (h : Fin (n + 1)) (pos : Bool) : Ex (Rn n) :=
  if pos then .sub (.reg (rDp n h.val)) (.reg (rDn n h.val))
  else .sub (.reg (rDn n h.val)) (.reg (rDp n h.val))

private theorem magExpr_dep (h : Fin (n + 1)) (p : Bool) : (magExpr h p).dep ≤ 4 := by
  cases p <;> exact (show (4 : ℕ) ≤ 4 from le_rfl)

private theorem magExpr_reads {h : Fin (n + 1)} {p : Bool} {r : Fin (Rn n)}
    (hr : r ∈ (magExpr h p).regs) :
    r = rDp n h.val ∨ r = rDn n h.val := by
  cases p <;> simp only [magExpr, Bool.false_eq_true, ite_false, ite_true, Ex.regs,
    List.mem_append, List.mem_singleton] at hr <;> tauto

private theorem magExpr_plain (h : Fin (n + 1)) (p : Bool) : (registerEnv n).RegsOk (magExpr h p) := by
  intro r hr
  have := h.isLt
  rcases magExpr_reads hr with rfl | rfl <;> exact plain_arr (by omega) (by omega)

private theorem magExpr_sep {h : Fin (n + 1)} {p : Bool} {r : Fin (Rn n)}
    (hr : r ∈ (magExpr h p).regs) : 80 ≤ r.val := by
  have := h.isLt
  rcases magExpr_reads hr with rfl | rfl
  · change 80 ≤ (rg n (80 + 8 * h.val + 5)).val
    rw [rg_val (by omega)]
    omega
  · change 80 ≤ (rg n (80 + 8 * h.val + 6)).val
    rw [rg_val (by omega)]
    omega

private theorem magExpr_ne (h : Fin (n + 1)) (p : Bool) (r : Fin (Rn n))
    (hr : r ∈ (magExpr h p).regs) : ¬ WinPairStage r := by
  have := magExpr_sep hr
  unfold WinPairStage
  omega

private theorem magExpr_ok {W : ℕ} (rho : Fin (Rn n) → ℕ)
    (hr : ∀ r, rho r ≤ W) (h : Fin (n + 1)) (p : Bool) :
    (magExpr h p).ok W rho := by
  cases p
  · exact ⟨hr _, hr _⟩
  · exact ⟨hr _, hr _⟩

private theorem driftRead {B W M : ℕ} {a : WinInput n} {s : RMState (Rn n) n}
    (h : Ready B W M a s) (i : Fin (n + 1)) :
    (s.reg (rDp n i.val) : ℤ) - s.reg (rDn n i.val) = winDrift a i := by
  rw [h.2.regs _ (keepArray i (c := 5) (by omega)), h.2.regs _ (keepArray i (c := 6) (by omega))]
  exact h.1.drift i

private def WinSignOf (a : WinInput n) (h : Fin (n + 1)) (p : Bool) : Prop :=
  if p then 0 < winDrift a h else winDrift a h < 0

private theorem sign_ne {a : WinInput n} {i : Fin (n + 1)} {p : Bool} (hp : WinSignOf a i p) :
    winDrift a i ≠ 0 := by
  cases p
  · exact ne_of_lt hp
  · exact ne_of_gt hp

private theorem magExpr_eq {B W M : ℕ} {a : WinInput n} {s : RMState (Rn n) n}
    (h : Ready B W M a s) {i : Fin (n + 1)} {p : Bool} (hp : WinSignOf a i p) :
    (magExpr i p).eval s.reg = (winDrift a i).natAbs := by
  have hread := driftRead h i
  unfold WinSignOf at hp
  generalize winDrift a i = d at hread hp ⊢
  rcases Int.eq_nat_or_neg d with ⟨m, rfl | rfl⟩
  · rw [Int.natAbs_natCast]
    cases p
    · change (m : ℤ) < 0 at hp
      omega
    · change s.reg (rDp n i.val) - s.reg (rDn n i.val) = m
      omega
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    cases p
    · change s.reg (rDn n i.val) - s.reg (rDp n i.val) = m
      omega
    · change 0 < -(m : ℤ) at hp
      omega

private theorem magIf {B : ℕ} {P Q : ℕ → ℕ → WinInput n → RMState (Rn n) n → Prop}
    (i : Fin (n + 1)) (p : Bool) (h : ∀ W M a s, P W M a s → Ready B W M a s)
    (z : RT B (fun W M a s => P W M a s ∧ (magExpr i p).eval s.reg = 0) Q)
    (nz : RT B (fun W M a s => P W M a s ∧ 0 < (magExpr i p).eval s.reg) Q) : RT B P Q := by
  refine RT.ifE0 (registerEnv n) (rFl n) (magExpr i p) (magExpr_plain i p)
    (by rw [envR_D]; exact (magExpr_dep i p).trans (by omega)) (by rw [envR_D]; omega)
    (plain_fl n) ?_ ?_ ?_ z nz
  · intro hr
    have := magExpr_sep hr
    change 80 ≤ (rg n 29).val at this
    rw [rg_val (by omega)] at this
    omega
  · exact fun W M a s hI hp => ⟨(h W M a s hp).2.clean, magExpr_ok _ hI.1 i p⟩
  · exact fun W M a s _ hp => ((h W M a s hp).2.regs _ (keepScalar (by omega))).trans
      (h W M a s hp).1.flag

private theorem signedSwitch {B : ℕ} {P Q : ℕ → ℕ → WinInput n → RMState (Rn n) n → Prop}
    (i : Fin (n + 1)) (h : ∀ W M a s, P W M a s → Ready B W M a s)
    (zero : RT B (fun W M a s => P W M a s ∧ winDrift a i = 0) Q)
    (sign : ∀ p, RT B (fun W M a s => P W M a s ∧ WinSignOf a i p) Q) : RT B P Q := by
  refine magIf i true h (magIf i false (fun W M a s hp => h W M a s hp.1) ?_ ?_) ?_
  · refine RT.mono zero (fun W M a s _ hp => ⟨hp.1.1, ?_⟩) (fun _ _ _ _ _ hq => hq)
    have hread := driftRead (h W M a s hp.1.1) i
    have hP : s.reg (rDp n i.val) - s.reg (rDn n i.val) = 0 := hp.1.2
    have hM : s.reg (rDn n i.val) - s.reg (rDp n i.val) = 0 := hp.2
    omega
  · refine RT.mono (sign false) (fun W M a s _ hp => ⟨hp.1.1, ?_⟩)
      (fun _ _ _ _ _ hq => hq)
    have hread := driftRead (h W M a s hp.1.1) i
    have hM : 0 < s.reg (rDn n i.val) - s.reg (rDp n i.val) := hp.2
    change winDrift a i < 0
    omega
  · refine RT.mono (sign true) (fun W M a s _ hp => ⟨hp.1, ?_⟩) (fun _ _ _ _ _ hq => hq)
    have hread := driftRead (h W M a s hp.1) i
    have hP : 0 < s.reg (rDp n i.val) - s.reg (rDn n i.val) := hp.2
    change 0 < winDrift a i
    omega

private def reverseAt (j : Fin (n + 1)) (p side : Bool) : Bool :=
  if (winSite j).isSome then p else if side then !p else p

private theorem modulus_pow {B W M : ℕ} {a : WinInput n} (h : WinPre B W M a) :
    B * M = B ^ a.width := by
  have hw : a.width = a.width - 1 + 1 := by have := h.width; omega
  calc
    B * M = B ^ (a.width - 1) * B := by rw [h.modulus, Nat.mul_comm]
    _ = B ^ (a.width - 1 + 1) := (pow_succ _ _).symm
    _ = _ := by rw [← hw]

private theorem coordDist {B W M : ℕ} {a : WinInput n} {s : RMState (Rn n) n}
    (h : Ready B W M a s) (j : Fin (n + 1)) (p : Bool) :
    winCoord s (winSite j) < B * M ∧
    winDist (B * M) (winCoord s (winSite j)) (reverseAt j p a.st.α) =
      winDist (B * M) (a.st.lp (B * M) j) p := by
  have hf := h.1.far j
  induction j using Fin.lastCases with
  | last =>
    have he := (h.2.regs _ (keepScalar (i := 2) (by omega))).trans h.1.offset
    simp only [winSite, Fin.lastCases_last, winCoord, Option.elim, he, lp_last] at ⊢
    rw [lp_last] at hf
    revert hf
    generalize a.st.α = side
    cases side <;> cases p <;>
      simp [apos, reverseAt, winSite, winDist] <;> omega
  | cast i =>
    have hs : s.slot i = a.st.xs i := (congrFun h.2.slots i).trans (h.1.slots i)
    rw [lp_cast] at hf
    simp only [reverseAt, winSite, Fin.lastCases_castSucc, Option.isSome, ite_true,
      winCoord, Option.elim, lp_cast, hs]
    exact ⟨by omega, trivial⟩

private theorem oriented {B W M : ℕ} {a : WinInput n} {s : RMState (Rn n) n}
    (h : Ready B W M a s) {j i : Fin (n + 1)} (hi : a.st.f.symm j = i)
    {p : Bool} (hp : WinSignOf a i p) :
    winDist (B ^ a.width) (winCoord s (winSite j)) (reverseAt j p a.st.α) =
      winDist (B * M) (a.st.lp (B * M) j) p ∧
    winDist (B * M) (a.st.lp (B * M) j) p - (a.tab.q + 1) = atDist (B * M) a j ∧
    atDrift a j ≠ 0 ∧ (magExpr i p).eval s.reg = (atDrift a j).natAbs := by
  have hd := (coordDist h j p).2
  have hg := magExpr_eq h hp
  unfold atDist atDrift
  rw [hi, ← modulus_pow h.1]
  refine ⟨hd, ?_, ?_, hg⟩
  · cases p
    · change winDrift a i < 0 at hp
      simp only [winDist, Bool.false_eq_true, ite_false, hV, show ¬ 0 < winDrift a i by omega]
    · change 0 < winDrift a i at hp
      simp only [winDist, ite_true, hV, ite_eq_left hp]
  · exact sign_ne hp

private def Better (N : ℕ) (a : WinInput n) (i j : Fin (n + 1)) : Prop :=
  atDist N a i * (atDrift a j).natAbs < atDist N a j * (atDrift a i).natAbs

private theorem compareSigned {B : ℕ} {P : ℕ → ℕ → WinInput n → RMState (Rn n) n → Prop}
    (u v ha hb : Fin (n + 1)) (huv : u ≠ v) (p q side : Bool)
    (h : ∀ W M a s, P W M a s → Ready B W M a s)
    (hHeads : ∀ W M a s, P W M a s → a.st.f.symm u = ha ∧ a.st.f.symm v = hb)
    (hSign : ∀ W M a s, P W M a s → WinSignOf a ha p ∧ WinSignOf a hb q ∧ a.st.α = side) :
    RT B P (fun W M a s => Ready B W M a s ∧
      (0 < s.reg (rWinTest n) ↔ Better (B * M) a u v) ∧
      ∃ s₀, P W M a s₀ ∧ s.reg (rWinLoc n) = s₀.reg (rWinLoc n)) := by
  obtain ⟨c, hc⟩ := winPair B (winSite u) (winSite v) (reverseAt u p side) (reverseAt v q side)
    (magExpr ha p) (magExpr hb q) (fun he => huv (winSite_inj he))
    (magExpr_plain ha p) (magExpr_plain hb q) (magExpr_dep ha p) (magExpr_dep hb q)
    (magExpr_ne ha p) (magExpr_ne hb q)
  refine ⟨c, fun W M a s hI hP => ?_⟩
  have hR := h W M a s hP
  obtain ⟨hu, hv⟩ := hHeads W M a s hP
  obtain ⟨hp, hq, hside⟩ := hSign W M a s hP
  obtain ⟨hdu, hVu, hnu, hmu⟩ := oriented hR hu hp
  obtain ⟨hdv, hVv, hnv, hmv⟩ := oriented hR hv hq
  rw [hside] at hdu hdv
  have hpow := modulus_pow hR.1
  have hqreg := (hR.2.regs _ (keepScalar (i := 5) (by omega))).trans hR.1.qReg
  have hereg := (hR.2.regs _ (keepScalar (i := 2) (by omega))).trans hR.1.offset
  have hf (j : Fin (n + 1)) (r : Bool) :
      a.tab.q + 1 ≤ winDist (B * M) (a.st.lp (B * M) j) r := by
    cases r
    · exact (hR.1.far j).1
    · exact (hR.1.far j).2
  have hpre : WinPairPre B W M a.width (winSite u) (winSite v)
      (reverseAt u p side) (reverseAt v q side) (magExpr ha p) (magExpr hb q) s := by
    refine ⟨hR.2.clean, hR.1.base, hR.1.width,
      (hR.2.regs _ (keepScalar (i := 6) (by omega))).trans hR.1.widthReg, hR.1.modulus,
      hpow ▸ (coordDist hR u p).1, hpow ▸ (coordDist hR v q).1,
      ?_, ?_, magExpr_ok _ hI.1 ha p, magExpr_ok _ hI.1 hb q, ?_, ?_, ?_⟩
    · rw [hqreg, hdu]; exact hf u p
    · rw [hqreg, hdv]; exact hf v q
    · rw [hmu]; exact Int.natAbs_pos.mpr hnu
    · rw [hmv]; exact Int.natAbs_pos.mpr hnv
    · rw [hqreg, hereg, hmu, hmv]; exact hR.1.capacity u v huv hnu hnv
  obtain ⟨s', ⟨ht, hcl, hsl, hfr⟩, he⟩ := hc W M (a.width, s) s hI ⟨rfl, hpre⟩
  have hloc : ¬ WinPairWrites n (rWinLoc n) := by
    rintro (hi | hi | ⟨i, hi⟩)
    · unfold WinPairStage at hi
      rw [rg_val (by omega)] at hi
      omega
    · exact rg_ne (i := 66) (j := 64) (by omega) (by omega) (by omega) hi
    · exact (rg_eq_Lr n i 66 (by omega)).not.mpr (by have := i.isLt; omega) hi
  refine ⟨s', ⟨⟨hR.1, hcl, hsl.trans hR.2.slots,
    fun r hr => (hfr r (fun hh => hr (clobberPair hh))).trans (hR.2.regs r hr)⟩,
    ht.trans ?_, s, hP, hfr _ hloc⟩, he⟩
  unfold WinPairLess Better
  rw [hdu, hdv, hqreg, hVu, hVv, hmu, hmv]

private theorem compareSide {B : ℕ} {P : ℕ → ℕ → WinInput n → RMState (Rn n) n → Prop}
    (u v ha hb : Fin (n + 1)) (huv : u ≠ v) (p q : Bool)
    (h : ∀ W M a s, P W M a s → Ready B W M a s)
    (hHeads : ∀ W M a s, P W M a s → a.st.f.symm u = ha ∧ a.st.f.symm v = hb)
    (hSign : ∀ W M a s, P W M a s → WinSignOf a ha p ∧ WinSignOf a hb q) :
    RT B P (fun W M a s => Ready B W M a s ∧
      (0 < s.reg (rWinTest n) ↔ Better (B * M) a u v) ∧
      ∃ s₀, P W M a s₀ ∧ s.reg (rWinLoc n) = s₀.reg (rWinLoc n)) := by
  have run (side : Bool) := compareSigned (P := fun W M a s => P W M a s ∧ a.st.α = side)
    u v ha hb huv p q side (fun W M a s hp => h W M a s hp.1)
    (fun W M a s hp => hHeads W M a s hp.1)
    (fun W M a s hp => ⟨(hSign W M a s hp.1).1, (hSign W M a s hp.1).2, hp.2⟩)
  have read : ∀ W M a s, P W M a s → s.reg (rAl n) = if a.st.α then 1 else 0 :=
    fun W M a s hp => ((h W M a s hp).2.regs _ (keepScalar (i := 3) (by omega))).trans
      (h W M a s hp).1.side
  refine RT.ifZ (rAl n) ?_ ?_
  · refine RT.mono (run false) (fun W M a s _ hp => ⟨hp.1, ?_⟩) ?_
    · have hh := read W M a s hp.1
      have hz := hp.2
      cases hside : a.st.α with
      | false => rfl
      | true =>
        have hone : s.reg (rAl n) = 1 := by simpa [hside] using hh
        exfalso
        omega
    · rintro _ _ _ _ _ ⟨hr, ht, s₀, hp, hl⟩
      exact ⟨hr, ht, s₀, hp.1, hl⟩
  · refine RT.mono (run true) (fun W M a s _ hp => ⟨hp.1, ?_⟩) ?_
    · have hh := read W M a s hp.1
      have hn := hp.2
      cases hside : a.st.α with
      | false => simp only [hside, Bool.false_eq_true, ite_false] at hh; omega
      | true => rfl
    · rintro _ _ _ _ _ ⟨hr, ht, s₀, hp, hl⟩
      exact ⟨hr, ht, s₀, hp.1, hl⟩

private def Stationary (a : WinInput n) (seen : List (Fin (n + 1))) : Prop :=
  ∀ j ∈ seen, atDrift a j = 0

private def Best (N : ℕ) (a : WinInput n) (seen : List (Fin (n + 1))) (j : Fin (n + 1)) : Prop :=
  j ∈ seen ∧ atDrift a j ≠ 0 ∧ ∀ i ∈ seen, atDrift a i ≠ 0 → ¬ Better N a i j

private def Scan (B : ℕ) (seen : List (Fin (n + 1))) (W M : ℕ)
    (a : WinInput n) (s : RMState (Rn n) n) : Prop :=
  Ready B W M a s ∧
    ((s.reg (rWinLoc n) = n + 1 ∧ Stationary a seen) ∨
      ∃ j, s.reg (rWinLoc n) = j.val ∧ Best (B * M) a seen j)

private theorem better_trans {N : ℕ} {a : WinInput n} {i j k : Fin (n + 1)}
    (hj : atDrift a j ≠ 0) (hij : Better N a i j) (hjk : ¬ Better N a k j) :
    ¬ Better N a k i := by
  unfold Better at *
  intro hk
  let m := fun l => atDist N a l
  let d := fun l => (atDrift a l).natAbs
  have hp : 0 < d j := Int.natAbs_pos.mpr hj
  have h₂ := Nat.mul_lt_mul_of_pos_right hk hp
  have h₃ := Nat.mul_le_mul_right (d i) (Nat.le_of_not_gt hjk)
  -- Multiply the two strict comparisons by the unused denominator, then cancel.
  have aux : (m i * d j) * d k < (m j * d i) * d k := by
    have hkp : 0 < d k := by
      apply Nat.pos_of_ne_zero
      intro hz
      change m k * d i < m i * d k at hk
      rw [hz, Nat.mul_zero] at hk
      exact (Nat.not_lt_zero _) hk
    exact Nat.mul_lt_mul_of_pos_right hij hkp
  change m k * d i * d j < m i * d k * d j at h₂
  change m j * d k * d i ≤ m k * d j * d i at h₃
  have e₁ : m i * d k * d j = m i * d j * d k := by ac_rfl
  have e₂ : m j * d i * d k = m j * d k * d i := by ac_rfl
  have e₃ : m k * d j * d i = m k * d i * d j := by ac_rfl
  rw [e₁] at h₂
  rw [e₂] at aux
  rw [e₃] at h₃
  exact (not_lt_of_ge h₃) (h₂.trans aux)

private theorem extendStationary {a : WinInput n} {seen : List (Fin (n + 1))} {u}
    (he : atDrift a u = 0) (hz : Stationary a seen) : Stationary a (seen ++ [u]) := by
  intro i hi
  rcases List.mem_append.mp hi with hi | hi
  · exact hz i hi
  · rw [List.mem_singleton.mp hi]; exact he

private theorem extendBest {N : ℕ} {a : WinInput n} {seen : List (Fin (n + 1))} {u j}
    (h : Best N a seen j) (huj : atDrift a u ≠ 0 → ¬ Better N a u j) : Best N a (seen ++ [u]) j := by
  refine ⟨List.mem_append_left _ h.1, h.2.1, fun i hi hd => ?_⟩
  rcases List.mem_append.mp hi with hi | hi
  · exact h.2.2 i hi hd
  · obtain rfl := List.mem_singleton.mp hi
    exact huj hd

private theorem firstBest {N : ℕ} {a : WinInput n} {seen : List (Fin (n + 1))} {u}
    (h : Stationary a seen) (hu : atDrift a u ≠ 0) : Best N a (seen ++ [u]) u := by
  refine ⟨by simp, hu, fun i hi hd => ?_⟩
  rcases List.mem_append.mp hi with hi | hi
  · exact (hd (h i hi)).elim
  · obtain rfl := List.mem_singleton.mp hi
    exact Nat.lt_irrefl _

private theorem replaceBest {N : ℕ} {a : WinInput n} {seen : List (Fin (n + 1))} {u j}
    (h : Best N a seen j) (hu : atDrift a u ≠ 0) (hl : Better N a u j) :
    Best N a (seen ++ [u]) u := by
  refine ⟨by simp, hu, fun i hi hd => ?_⟩
  rcases List.mem_append.mp hi with hi | hi
  · exact better_trans h.2.1 hl (h.2.2 i hi hd)
  · obtain rfl := List.mem_singleton.mp hi
    exact Nat.lt_irrefl _

private theorem scanAt {B W M : ℕ} {a : WinInput n} {s : RMState (Rn n) n}
    {seen : List (Fin (n + 1))} {j : Fin (n + 1)}
    (h : Scan B seen W M a s) (hl : s.reg (rWinLoc n) = j.val) :
    Best (B * M) a seen j := by
  rcases h.2 with ⟨he, _⟩ | ⟨i, hi, hb⟩
  · have hlt := j.isLt
    omega
  · have hji : j = i := Fin.ext (hl.symm.trans hi)
    rw [hji]
    exact hb

private theorem scanSentinel {B W M : ℕ} {a : WinInput n} {s : RMState (Rn n) n}
    {seen : List (Fin (n + 1))}
    (h : Scan B seen W M a s) (hl : s.reg (rWinLoc n) = n + 1) :
    Stationary a seen := by
  rcases h.2 with ⟨_, hs⟩ | ⟨j, hj, _⟩
  · exact hs
  · have hlt := j.isLt
    omega

private theorem scanSwitch {B : ℕ} {seen : List (Fin (n + 1))}
    {P Q : ℕ → ℕ → WinInput n → RMState (Rn n) n → Prop}
    (h : ∀ W M a s, P W M a s → Scan B seen W M a s)
    (empty : RT B (fun W M a s => P W M a s ∧ Stationary a seen) Q)
    (found : ∀ j : Fin (n + 1),
      RT B (fun W M a s => P W M a s ∧ s.reg (rWinLoc n) = j.val ∧ Best (B * M) a seen j) Q) :
    RT B P Q := by
  refine RT.mono (winSwitch (rWinLoc n) (n + 2) le_rfl
    (plain_ge (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega))
    (fun W M a s hp => (h W M a s hp).1) ?_) ?_ (fun _ _ _ _ _ hq => hq)
  · intro i hi
    by_cases he : i = n + 1
    · subst i
      exact RT.mono empty (fun W M a s _ hp =>
        ⟨hp.1, scanSentinel (h W M a s hp.1) hp.2⟩) (fun _ _ _ _ _ hq => hq)
    · exact RT.mono (found ⟨i, by omega⟩) (fun W M a s _ hp =>
        ⟨hp.1, hp.2, scanAt (h W M a s hp.1) hp.2⟩) (fun _ _ _ _ _ hq => hq)
  · intro W M a s _ hp
    refine ⟨hp, ?_⟩
    rcases (h W M a s hp).2 with ⟨hz, _⟩ | ⟨j, hj, _⟩
    · omega
    · have := j.isLt
      omega

private theorem setBest {B : ℕ} {seen : List (Fin (n + 1))}
    {P : ℕ → ℕ → WinInput n → RMState (Rn n) n → Prop}
    (u : Fin (n + 1)) (h : ∀ W M a s, P W M a s → Ready B W M a s)
    (hb : ∀ W M a s, P W M a s → Best (B * M) a seen u) :
    RT B P (Scan B seen) := by
  refine setWin 66 u.val (by omega) h (fun W M a s hp => ?_) ?_
  · have := u.isLt
    have := (h W M a s hp).1.switchCap
    omega
  · intro W M a s hp
    have hr := h W M a s hp
    exact ⟨⟨hr.1, frameSet hr.2 (by omega) _⟩,
      Or.inr ⟨u, Function.update_self _ _ _, hb W M a s hp⟩⟩

private theorem compareBest (B : ℕ) (seen : List (Fin (n + 1))) (u j ha : Fin (n + 1))
    (hu : u ∉ seen) (p : Bool) :
    RT B (fun W M a s => (Scan B seen W M a s ∧ a.st.f.symm u = ha ∧ WinSignOf a ha p) ∧
      s.reg (rWinLoc n) = j.val ∧ Best (B * M) a seen j) (Scan B (seen ++ [u])) := by
  let P := fun W M (a : WinInput n) s => (Scan B seen W M a s ∧ a.st.f.symm u = ha ∧ WinSignOf a ha p) ∧
      s.reg (rWinLoc n) = j.val ∧ Best (B * M) a seen j
  have ready : ∀ W M a s, P W M a s → Ready B W M a s := fun _ _ _ _ hp => hp.1.1.1
  by_cases he : u = j
  · refine RT.mono (RT.skip (P := fun (_ : ℕ) (_ : ℕ) (_ : WinInput n) (_ : RMState (Rn n) n) =>
      False)) (fun _ _ _ _ _ hp => ?_) (fun _ _ _ _ _ hq => hq.elim)
    apply hu
    rw [he]
    exact hp.2.2.1
  refine headSwitch (P := P) j ready fun hb => ?_
  let P' := fun W M (a : WinInput n) s => P W M a s ∧ a.st.f.symm j = hb
  have ready' : ∀ W M a s, P' W M a s → Ready B W M a s := fun _ _ _ _ hp => hp.1.1.1.1
  refine signedSwitch (P := P') hb ready' ?_ fun q => ?_
  · refine RT.mono (RT.skip (P := fun (_ : ℕ) (_ : ℕ) (_ : WinInput n) (_ : RMState (Rn n) n) =>
      False)) (fun W M a s _ hp => ?_) (fun _ _ _ _ _ hq => hq.elim)
    have hbest := hp.1.1.2.2.2.1
    unfold atDrift at hbest
    apply hbest
    rw [hp.1.2]
    exact hp.2
  · let P'' := fun W M (a : WinInput n) s => P' W M a s ∧ WinSignOf a hb q
    have cmp := compareSide (P := P'') u j ha hb he p q
      (fun W M a s hp => ready' W M a s hp.1)
      (fun _ _ _ _ hp => ⟨hp.1.1.1.2.1, hp.1.2⟩)
      (fun _ _ _ _ hp => ⟨hp.1.1.1.2.2, hp.2⟩)
    refine RT.seq cmp (RT.ifZ (rWinTest n) ?_ ?_)
    · refine RT.mono RT.skip ?_ (fun _ _ _ _ _ hq => hq)
      rintro W M a s _ ⟨⟨hR, ht, s₀, hp, hl⟩, hz⟩
      have hn : ¬ Better (B * M) a u j := fun hh => (Nat.not_lt_zero _) (hz ▸ ht.mpr hh)
      exact ⟨hR, Or.inr ⟨j, hl.trans hp.1.1.2.1, extendBest hp.1.1.2.2 (fun _ => hn)⟩⟩
    · refine setBest u (fun _ _ _ _ hp => hp.1.1) ?_
      rintro W M a s ⟨⟨_, ht, s₀, hp, _⟩, hpos⟩
      have hsign := hp.1.1.1.2.2
      have hhead := hp.1.1.1.2.1
      have hdu : atDrift a u ≠ 0 := by
        unfold atDrift
        rw [hhead]
        exact sign_ne hsign
      exact replaceBest hp.1.1.2.2 hdu (ht.mp hpos)

private theorem scanStep (B : ℕ) (seen : List (Fin (n + 1))) (u : Fin (n + 1)) (hu : u ∉ seen) :
    RT B (Scan B seen) (Scan B (seen ++ [u])) := by
  refine headSwitch u (fun _ _ _ _ hp => hp.1) fun ha => ?_
  let P := fun W M (a : WinInput n) s => Scan B seen W M a s ∧ a.st.f.symm u = ha
  refine signedSwitch (P := P) ha (fun _ _ _ _ hp => hp.1.1) ?_ fun p => ?_
  · refine RT.mono RT.skip ?_ (fun _ _ _ _ _ hq => hq)
    intro W M a s _ hp
    have hz : atDrift a u = 0 := by unfold atDrift; rw [hp.1.2, hp.2]
    refine ⟨hp.1.1.1, ?_⟩
    rcases hp.1.1.2 with ⟨hl, hs⟩ | ⟨j, hl, hb⟩
    · exact Or.inl ⟨hl, extendStationary hz hs⟩
    · exact Or.inr ⟨j, hl, extendBest hb (fun hn => (hn hz).elim)⟩
  · refine scanSwitch (seen := seen) (fun _ _ _ _ hp => hp.1.1) ?_ fun j => ?_
    · refine setBest u (fun _ _ _ _ hp => hp.1.1.1.1) ?_
      intro W M a s hp
      apply firstBest hp.2
      unfold atDrift
      rw [hp.1.1.2]
      have hsign := hp.1.2
      exact sign_ne hsign
    · exact RT.mono (compareBest B seen u j ha hu p)
        (fun _ _ _ _ _ hp => ⟨⟨hp.1.1.1, hp.1.1.2, hp.1.2⟩, hp.2⟩)
        (fun _ _ _ _ _ hq => hq)

private theorem outputs {B : ℕ} {P Q : ℕ → ℕ → WinInput n → RMState (Rn n) n → Prop}
    (idx flag : ℕ) (hidx : idx ≤ n + 1) (hflag : flag ≤ 1)
    (h : ∀ W M a s, P W M a s → Ready B W M a s)
    (hq : ∀ W M a s, P W M a s →
      Q W M a ((s.setReg (rWinHead n) idx).setReg (rWinNone n) flag)) : RT B P Q := by
  refine RT.seq (Q := fun W M a s => ∃ s₀, P W M a s₀ ∧ s = s₀.setReg (rWinHead n) idx) ?_ ?_
  · exact setWin 65 idx (by omega) h
      (fun W M a s hp => hidx.trans (by have := (h W M a s hp).1.switchCap; omega))
      (fun _ _ _ s hp => ⟨s, hp, rfl⟩)
  · have hr : ∀ W M a s, (∃ s₀, P W M a s₀ ∧ s = s₀.setReg (rWinHead n) idx) →
        Ready B W M a s := by
      rintro W M a s ⟨s₀, hp, rfl⟩
      exact ⟨(h W M a s₀ hp).1, frameSet (h W M a s₀ hp).2 (by omega) _⟩
    exact setWin 67 flag (by omega) hr
      (fun W M a s hp => hflag.trans (by have := (hr W M a s hp).1.switchCap; omega))
      (fun W M a s hp => by obtain ⟨s₀, hP, rfl⟩ := hp; exact hq W M a s₀ hP)

private theorem bestIsWin {N : ℕ} {a : WinInput n} {j : Fin (n + 1)}
    (h : Best N a (List.finRange (n + 1)) j) : IsWin N a.tab a.st (a.st.f.symm j) := by
  refine ⟨h.2.1, fun i hi => ?_⟩
  have h₁ := h.2.2 (a.st.f i) (by simp)
  unfold Better at h₁
  have hj : atDist N a j = hV N a.tab.q (atDrift a j) (a.st.hp N (a.st.f.symm j)) := by
    simp only [atDist, St.hp, Equiv.apply_symm_apply]
  have hi' : atDrift a (a.st.f i) = hdr a.tab a.st.s i := by
    simp only [atDrift, winDrift, Equiv.symm_apply_apply]
  have hv : atDist N a (a.st.f i) = hV N a.tab.q (hdr a.tab a.st.s i) (a.st.hp N i) := by
    simp only [atDist, hi', St.hp]
  rw [hj, hi', hv] at h₁
  exact Nat.le_of_not_gt (h₁ hi)

private theorem finish (B : ℕ) : RT B (Scan B (List.finRange (n + 1)))
    (fun _ M a s => WinPost (B * M) a s) := by
  refine scanSwitch (fun _ _ _ _ hp => hp) ?_ fun j => ?_
  · refine outputs 0 1 (by omega) le_rfl (fun _ _ _ _ hp => hp.1.1) ?_
    intro W M a s hp
    have hR := hp.1.1
    have hl : s.reg (rWinLoc n) = n + 1 := by
      rcases hp.1.2 with ⟨he, _⟩ | ⟨j, _, hj⟩
      · exact he
      · exact (hj.2.1 (hp.2 j hj.1)).elim
    refine ⟨frameSet (frameSet hR.2 (by omega) 0) (by omega) 1, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
    · exact Function.update_self _ _ _
    · rw [regSetKeep _ (i := 66) (j := 67) (by omega) (by omega) (by omega),
        regSetKeep _ (i := 66) (j := 65) (by omega) (by omega) (by omega)]
      exact hl
    · rw [regSetKeep _ (i := 65) (j := 67) (by omega) (by omega) (by omega)]
      exact Function.update_self _ _ _
    · intro h
      have hh := hp.2 (a.st.f h) (by simp)
      simpa only [atDrift, winDrift, Equiv.symm_apply_apply] using hh
  · refine headSwitch j (fun _ _ _ _ hp => hp.1.1) fun h => ?_
    refine outputs h.val 0 (by have := h.isLt; omega) (by omega) (fun _ _ _ _ hp => hp.1.1.1) ?_
    intro W M a s hp
    change (Scan B (List.finRange (n + 1)) W M a s ∧
      s.reg (rWinLoc n) = j.val ∧ Best (B * M) a (List.finRange (n + 1)) j) ∧
      a.st.f.symm j = h at hp
    have hR := hp.1.1.1
    have hj : j = a.st.f h := by rw [← hp.2, Equiv.apply_symm_apply]
    refine ⟨frameSet (frameSet hR.2 (by omega) _) (by omega) 0, Or.inr ⟨?_, h, ?_, ?_, ?_⟩⟩
    · exact Function.update_self _ _ _
    · rw [regSetKeep _ (i := 65) (j := 67) (by omega) (by omega) (by omega)]
      exact Function.update_self _ _ _
    · rw [regSetKeep _ (i := 66) (j := 67) (by omega) (by omega) (by omega),
        regSetKeep _ (i := 66) (j := 65) (by omega) (by omega) (by omega), hp.1.2.1, hj]
    · rw [← hp.2]
      exact bestIsWin hp.1.2.2

/-- The small comparison registers are zero on return, so the caller can reestablish
the ordinary-step register bound from the frame and the head-index bound. -/
def WinCleared (s : RMState (Rn n) n) : Prop :=
  ∀ i, (33 ≤ i ∧ i ≤ 38) ∨ (62 ≤ i ∧ i ≤ 64) → s.reg (rg n i) = 0

private theorem clearWork (B : ℕ) :
    RT B (fun _ M (a : WinInput n) s => WinPost (B * M) a s)
      (fun _ M a s => WinPost (B * M) a s ∧ WinCleared s) := by
  let l := [33, 34, 35, 36, 37, 38, 62, 63, 64]
  have mem (i : ℕ) : i ∈ l ↔ (33 ≤ i ∧ i ≤ 38) ∨ (62 ≤ i ∧ i ≤ 64) := by
    simp only [l, List.mem_cons, List.not_mem_nil, or_false]
    omega
  let I := fun (seen : List ℕ) (_ : ℕ) M (a : WinInput n) s =>
    WinPost (B * M) a s ∧ ∀ i ∈ seen, s.reg (rg n i) = 0
  refine RT.mono (RT.forEach l I ?_)
    (fun _ _ _ _ _ hp => ⟨hp, fun _ hi => (List.not_mem_nil hi).elim⟩)
    (fun _ _ _ _ _ hq => ⟨hq.1, fun i hi => hq.2 i ((mem i).mpr hi)⟩)
  intro seen i rest eqList
  have hi : i ∈ l := by rw [eqList]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hrange := (mem i).mp hi
  have hb : i < 80 := by omega
  have hd : (registerEnv n).Plain (rg n i) := plain_ge (by omega) (by omega)
  have hw : WinClobber (rg n i) := by
    unfold WinClobber
    rw [rg_val (by omega)]
    omega
  refine RT.assign (registerEnv n) (rg n i) (.const 0)
    (by intro r hr; simp [Ex.regs] at hr) (by simp [Ex.dep, envR_D]) hd.1
    (fun W M a s _ hp => ⟨hp.1.1.clean, Nat.zero_le W⟩) ?_
  intro W M a s _ h
  change I (seen ++ [i]) W M a (s.setReg (rg n i) 0)
  have same (k : ℕ) (hk : k < 80) (hne : k ≠ i) :=
    regSetKeep s hk hb hne 0
  have hf := frameWrite h.1.1 hd hw 0
  refine ⟨⟨hf, ?_⟩, ?_⟩
  · rw [same 65 (by omega) (by omega), same 66 (by omega) (by omega),
      same 67 (by omega) (by omega)]
    exact h.1.2
  · intro k hk
    by_cases he : k = i
    · subst k
      exact Function.update_self _ _ _
    · have hs : k ∈ seen := (List.mem_append.mp hk).resolve_right
        (fun hh => he (List.mem_singleton.mp hh))
      have hkl : k ∈ l := by rw [eqList]; exact List.mem_append_left _ hs
      have hbound := (mem k).mp hkl
      rw [same k (by omega) he]
      exact h.2 k hs

/-- Scan all head locations at a far checkpoint. A nonzero no-drift flag certifies that
every head is stationary. Otherwise register 65 supplies an `IsWin` witness for `jump_spec`. -/
theorem winSelect (B : ℕ) :
    RT B (fun W M (a : WinInput n) s => s = a.entry ∧ WinPre B W M a)
      (fun _ M a s => WinPost (B * M) a s ∧ WinCleared s) := by
  have start : RT B (fun W M (a : WinInput n) s => s = a.entry ∧ WinPre B W M a) (Scan B []) := by
    have ready : ∀ W M (a : WinInput n) s, s = a.entry ∧ WinPre B W M a → Ready B W M a s := by
      rintro W M a s ⟨rfl, hp⟩
      exact ⟨hp, hp.clean, rfl, fun _ _ => rfl⟩
    refine setWin 66 (n + 1) (by omega) ready (fun W M a s hp => ?_) ?_
    · have := hp.2.switchCap
      omega
    · intro W M a s hp
      exact ⟨⟨hp.2, frameSet (ready W M a s hp).2 (by omega) _⟩,
        Or.inl ⟨Function.update_self _ _ _, fun _ hj => (List.not_mem_nil hj).elim⟩⟩
  refine RT.seq start (RT.seq (RT.forEach (List.finRange (n + 1)) (Scan B) ?_)
    (RT.seq (finish B) (clearWork B)))
  intro seen u rest he
  have hnd : (seen ++ u :: rest).Nodup := he ▸ List.nodup_finRange _
  apply scanStep
  intro hu
  have hpair : List.Pairwise (fun x y : Fin (n + 1) => x ≠ y) (seen ++ u :: rest) := hnd
  have hsep := List.pairwise_append.mp hpair
  exact hsep.2.2 u hu u (by simp) rfl

end Agafonov.Holzer.Alg
