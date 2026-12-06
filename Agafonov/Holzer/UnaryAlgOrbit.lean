module
public import Agafonov.Holzer.UnaryAlgOrbAsg
public import Agafonov.Holzer.UnaryDiagCode
@[expose] public section

/-!
# The all-letter orbit register loop (Holzer, Theorem 17)

A checkpoint that starts on an all-letter cycle follows that cycle for one state-count
worth of iterations. The loop counts positive and negative movements through the first
return to its start and restores the original state register.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

variable {n : ℕ}

/-- The entry register file, decoded table code, and scalar bound for an orbit pass. -/
structure OrbitInput (n : ℕ) where
  entry : RMState (Rn n) n
  e : ℕ
  Z : ℕ

abbrev OrbitInput.tab (a : OrbitInput n) : Tab (n + 1) := codeTab (n + 1) a.e

abbrev OrbitInput.start (a : OrbitInput n) : ℕ := a.entry.reg (rS n)

/-- The lookup bounds and the all-letter history needed by the orbit pass. -/
structure OrbitPre (a : OrbitInput n) : Prop where
  code : a.entry.reg (rE0 n) = a.e
  count : a.entry.reg (rQ n) = codeQ a.e
  lookup : LkP n a.Z a.entry.reg
  history : Lookback a.tab a.start

/-- The registers that can differ after the orbit pass. -/
def OrbitWrites (i : ℕ) : Prop :=
  LkT i ∨ i = 7 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨
    (80 ≤ i ∧ ((i - 80) % 8 = 5 ∨ (i - 80) % 8 = 6))

private def OrbitWork (i : ℕ) : Prop := i = 0 ∨ OrbitWrites i

private abbrev allLetter (n : ℕ) : ℕ := viewIdx (fun _ : Fin (n + 1) => (1 : Fin 3))

private theorem orbitViewBound {a : OrbitInput n} (h : OrbitPre a) : allLetter n ≤ a.Z :=
  (viewIdx_lt (n + 1) _).le.trans h.lookup.2.1

private theorem orbitLookup {W : ℕ} {a : OrbitInput n} {s : RMState (Rn n) n}
    (h : OrbitPre a) (hf : FrameT n W a.Z OrbitWork (fun _ => False) a.entry s) :
    LkP n a.Z s.reg := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hq := hf.reg 5 (by omega) (by simp [OrbitWork, OrbitWrites, LkT])
  unfold LkP
  rw [hq]
  exact h.lookup

private theorem orbitSmall {i : ℕ} (hi : i < Rn n) (h6 : i ≠ 6) (h24 : i ≠ 24)
    (hs : i < 40 ∨ 52 ≤ i) : SmallReg n (rg n i) :=
  smallReg_rg hi h6 h24 (by omega)

private theorem orbitPlain {i : ℕ} (hi : i < Rn n) (hp : i < 10 ∨ 24 ≤ i) :
    (registerEnv n).Plain (rg n i) := envR_plain hi hp

private theorem orbitExpr {d : Fin (Rn n)} {e : Ex (Rn n)}
    (hd : (registerEnv n).Plain d) (hr : (registerEnv n).RegsOk e) (hp : e.dep ≤ (registerEnv n).D) :
    (registerEnv n).RegsOk e ∧ e.dep ≤ (registerEnv n).D ∧
      (∀ j, j < (registerEnv n).D → (registerEnv n).tmp j ≠ d) ∧ d ≠ (registerEnv n).z1 ∧ d ≠ (registerEnv n).z2 :=
  ⟨hr, hp, hd.1, hd.2.1, hd.2.2⟩

private def orbitSeed (n : ℕ) : List (Fin (Rn n) × Ex (Rn n)) :=
  (List.range (n + 1)).flatMap (fun h => [(rDp n h, .const 0), (rDn n h, .const 0)]) ++
    [(rV n, .const (allLetter n)), (rPz n, .const 1), (rOS n, .reg (rS n)),
      (rCt n, .reg (rQ n))]

private theorem orbitSeedMem {p : Fin (Rn n) × Ex (Rn n)} :
    p ∈ orbitSeed n ↔
      (∃ h, h < n + 1 ∧ (p = (rDp n h, .const 0) ∨ p = (rDn n h, .const 0))) ∨
      p = (rV n, .const (allLetter n)) ∨ p = (rPz n, .const 1) ∨
        p = (rOS n, .reg (rS n)) ∨ p = (rCt n, .reg (rQ n)) := by
  simp only [orbitSeed, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.mem_nil_iff, or_false]

private theorem orbitSeedIndependent : AsgInd (orbitSeed n) := by
  unfold orbitSeed
  refine asgInd_append (asgInd_flatMap (fun h hh => ?_) ?_) ?_ ?_
  · rw [List.mem_range] at hh
    simp (disch := omega) [AsgInd, Ex.regs, rg_eq_iff]
  · refine List.Nodup.pairwise_of_forall_ne List.nodup_range (fun x hx y hy hxy => ?_)
    rw [List.mem_range] at hx hy
    intro p hp q hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp (disch := omega) [Ex.regs, rg_eq_iff] <;> omega
  · simp (disch := omega) [AsgInd, Ex.regs, rg_eq_iff]
  · intro p hp q hq
    obtain ⟨h, hh, hp⟩ := List.mem_flatMap.1 hp
    rw [List.mem_range] at hh
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      simp (disch := omega) [Ex.regs, rg_eq_iff] <;> omega

private theorem orbitSeedGood : AsgGood (registerEnv n) (orbitSeed n) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  intro p hp
  rcases orbitSeedMem.mp hp with ⟨h, hh, rfl | rfl⟩ | rfl | rfl | rfl | rfl
  all_goals
    refine orbitExpr (orbitPlain (by omega) (by omega)) ?_ (by change 1 ≤ 12; decide)
    first
    | exact regsOk_reg _ (orbitPlain (by omega) (by omega))
    | intro r hr; simp [Ex.regs] at hr

private theorem orbitSeedWrite {p : Fin (Rn n) × Ex (Rn n)} (hp : p ∈ orbitSeed n) :
    ∃ i, i < Rn n ∧ p.1 = rg n i ∧ OrbitWork i ∧ i ≠ 29 ∧ i ≠ 0 := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  rcases orbitSeedMem.mp hp with ⟨h, hh, rfl | rfl⟩ | rfl | rfl | rfl | rfl
  · exact ⟨80 + 8 * h + 5, by omega, rfl, by unfold OrbitWork OrbitWrites; omega, by omega, by omega⟩
  · exact ⟨80 + 8 * h + 6, by omega, rfl, by unfold OrbitWork OrbitWrites; omega, by omega, by omega⟩
  · exact ⟨7, by omega, rfl, by simp [OrbitWork, OrbitWrites], by omega, by omega⟩
  · exact ⟨59, by omega, rfl, by simp [OrbitWork, OrbitWrites], by omega, by omega⟩
  · exact ⟨60, by omega, rfl, by simp [OrbitWork, OrbitWrites], by omega, by omega⟩
  · exact ⟨61, by omega, rfl, by simp [OrbitWork, OrbitWrites], by omega, by omega⟩

private structure OrbitProgress (i W : ℕ) (a : OrbitInput n) (s : RMState (Rn n) n) : Prop where
  pre : OrbitPre a
  frame : FrameT n W a.Z OrbitWork (fun _ => False) a.entry s
  saved : s.reg (rOS n) = a.entry.reg (rS n)
  view : s.reg (rV n) = allLetter n
  state : s.reg (rS n) = orb a.tab a.start i
  running : s.reg (rPz n) = if perA a.tab a.start i = 0 then 1 else 0
  right : ∀ h : Fin (n + 1),
    s.reg (rDp n h.val) = dpA a.tab a.start h i
  left : ∀ h : Fin (n + 1),
    s.reg (rDn n h.val) = dnA a.tab a.start h i

private theorem orbitSeedBound {a : OrbitInput n} {W : ℕ} (h : OrbitPre a)
    (hg : Good n W a.Z a.entry.reg) {p : Fin (Rn n) × Ex (Rn n)}
    (hp : p ∈ orbitSeed n) : p.2.eval a.entry.reg ≤ a.Z := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  rcases orbitSeedMem.mp hp with ⟨j, hj, rfl | rfl⟩ | rfl | rfl | rfl | rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact orbitViewBound h
  · change 1 ≤ a.Z
    have := hg.hZ
    omega
  · exact hg.hb _ (orbitSmall (by omega) (by omega) (by omega) (by omega))
  · exact hg.hb _ (orbitSmall (by omega) (by omega) (by omega) (by omega))

private theorem orbitInit (B : ℕ) :
    RT (S := n) B
      (fun W _ (a : OrbitInput n) s => s = a.entry ∧ Good n W a.Z s.reg ∧ OrbitPre a)
      (fun W _ a s => OrbitProgress 0 W a s ∧ s.reg (rCt n) = codeQ a.e) := by
  refine RT.stage (fun a : OrbitInput n => a.Z) (orbitSeed n) orbitSeedGood orbitSeedIndependent ?_ ?_
  · rintro W M a s hs ⟨rfl, hg, hp⟩
    refine ⟨hg, fun p hm => ?_⟩
    have hpow : a.Z ≤ a.Z ^ 6 := Nat.le_self_pow (by decide) a.Z
    have hZW := hpow.trans hg.hW
    have h := (orbitSeedBound hp hg hm).trans hZW
    rcases orbitSeedMem.mp hm with ⟨j, hj, rfl | rfl⟩ | rfl | rfl | rfl | rfl <;> exact h
  · rintro W M a s hs ⟨rfl, hg, hp⟩
    have frame := (FrameT.refl (T := OrbitWork) (J := fun _ => False) (s0 := a.entry) hg).asg
      orbitSeedGood orbitSeedIndependent
      (fun p hm => by
        obtain ⟨i, hi, he, _, hn, _⟩ := orbitSeedWrite hm
        rw [he]
        exact rg_ne hi (by omega) hn)
      (fun p hm _ => orbitSeedBound hp hg hm)
      (fun p hm => by
        obtain ⟨i, hi, he, hwrite, _, _⟩ := orbitSeedWrite hm
        exact ⟨i, hi, he, Or.inl hwrite⟩)
    have get := asgRun_mem (orbitSeed n) a.entry.reg orbitSeedIndependent
    refine ⟨⟨hp, frame, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact get (rOS n, .reg (rS n)) (orbitSeedMem.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact get (rV n, .const (allLetter n)) (orbitSeedMem.mpr (Or.inr (Or.inl rfl)))
    · refine asgRun_not (orbitSeed n) a.entry.reg (rS n) (fun p hm => ?_)
      obtain ⟨i, hi, he, _, _, hn⟩ := orbitSeedWrite hm
      rw [he]
      exact rg_ne hi (by omega) hn
    · exact get (rPz n, .const 1) (orbitSeedMem.mpr (Or.inr (Or.inr (Or.inl rfl))))
    · intro h
      exact get (rDp n h.val, .const 0) (orbitSeedMem.mpr (Or.inl ⟨h.val, h.isLt, Or.inl rfl⟩))
    · intro h
      exact get (rDn n h.val, .const 0) (orbitSeedMem.mpr (Or.inl ⟨h.val, h.isLt, Or.inr rfl⟩))
    · exact (get (rCt n, .reg (rQ n))
        (orbitSeedMem.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans hp.count

private theorem orbitIterRead {p : Fin (Rn n) × Ex (Rn n)} (hp : p ∈ orbLst n)
    {r : Fin (Rn n)} (hr : r ∈ p.2.regs) :
    (registerEnv n).Plain r ∧ SmallReg n r := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  rcases orbLst_mem.mp hp with ⟨h, hh, rfl | rfl⟩ | rfl | rfl
  · simp only [dpE, Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals exact ⟨orbitPlain (by omega) (by omega), orbitSmall (by omega) (by omega) (by omega) (by omega)⟩
  · simp only [dnE, Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil, false_or] at hr
    rcases hr with rfl | rfl | rfl
    all_goals exact ⟨orbitPlain (by omega) (by omega), orbitSmall (by omega) (by omega) (by omega) (by omega)⟩
  · simp only [sE, Ex.regs, List.mem_singleton] at hr
    subst r
    exact ⟨orbitPlain (by omega) (by omega), orbitSmall (by omega) (by omega) (by omega) (by omega)⟩
  · simp only [zE, Ex.neq, Ex.regs, List.mem_append, List.mem_singleton, List.not_mem_nil,
      false_or, or_assoc] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨orbitPlain (by omega) (by omega), orbitSmall (by omega) (by omega) (by omega) (by omega)⟩

private theorem orbitIterGood : AsgGood (registerEnv n) (orbLst n) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hplain : ∀ p ∈ orbLst n, (registerEnv n).Plain p.1 := by
    intro p hp
    rcases orbLst_mem.mp hp with ⟨h, hh, rfl | rfl⟩ | rfl | rfl <;> exact orbitPlain (by omega) (by omega)
  intro p hp
  refine orbitExpr (hplain p hp) (fun r hr => (orbitIterRead hp hr).1) ?_
  rcases orbLst_mem.mp hp with ⟨h, hh, rfl | rfl⟩ | rfl | rfl
  · change 6 ≤ 12
    decide
  · change 6 ≤ 12
    decide
  · change 1 ≤ 12
    decide
  · change 8 ≤ 12
    decide

private theorem orbitIterWrite {p : Fin (Rn n) × Ex (Rn n)} (hp : p ∈ orbLst n) :
    ∃ i, i < Rn n ∧ p.1 = rg n i ∧ OrbitWork i ∧ i ≠ 29 := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  rcases orbLst_mem.mp hp with ⟨h, hh, rfl | rfl⟩ | rfl | rfl
  · exact ⟨80 + 8 * h + 5, by omega, rfl, by unfold OrbitWork OrbitWrites; omega, by omega⟩
  · exact ⟨80 + 8 * h + 6, by omega, rfl, by unfold OrbitWork OrbitWrites; omega, by omega⟩
  · exact ⟨0, by omega, rfl, Or.inl rfl, by omega⟩
  · exact ⟨59, by omega, rfl, by simp [OrbitWork, OrbitWrites], by omega⟩

private theorem orbitIterOk {W Z : ℕ} {ρ : Fin (Rn n) → ℕ} (hg : Good n W Z ρ)
    {p : Fin (Rn n) × Ex (Rn n)} (hp : p ∈ orbLst n) : p.2.ok W ρ := by
  have hZ : 2 ≤ Z := by have := hg.hZ; omega
  apply Ex.ok_of_po hZ
  · exact fun r hr => hg.hb r (orbitIterRead hp hr).2
  · have h1 : 1 ≤ Z := by omega
    rcases orbLst_mem.mp hp with ⟨h, hh, rfl | rfl⟩ | rfl | rfl
    · exact ⟨trivial, trivial, trivial, hZ⟩
    · exact ⟨trivial, trivial, h1, trivial⟩
    · trivial
    · exact ⟨trivial, h1, h1, ⟨trivial, trivial⟩, trivial, trivial⟩
  · rcases orbLst_mem.mp hp with ⟨h, hh, rfl | rfl⟩ | rfl | rfl
    · exact ⟨trivial, trivial, trivial, trivial, by change 0 < 2; decide⟩
    · exact ⟨trivial, trivial, trivial, trivial⟩
    · trivial
    · exact ⟨trivial, trivial, trivial, ⟨trivial, trivial⟩, trivial, trivial⟩
  · refine (Nat.pow_le_pow_right (by omega) ?_).trans hg.hW
    rcases orbLst_mem.mp hp with ⟨h, hh, rfl | rfl⟩ | rfl | rfl
    · change 3 ≤ 6
      decide
    · change 3 ≤ 6
      decide
    · change 1 ≤ 6
      decide
    · change 3 ≤ 6
      decide

private theorem orbitRunningNext {s d p : ℕ} :
    (if p = 0 then 1 else 0) * (1 - (1 - ((d - s) + (s - d)))) =
      (if (if p = 0 ∧ d = s then 1 else p) = 0 then 1 else 0) := by
  by_cases hp : p = 0
  · by_cases hd : d = s
    · simp [hp, hd]
    · have habs : 1 ≤ (d - s) + (s - d) := by omega
      simp [hp, hd, Nat.sub_eq_zero_of_le habs]
  · simp [hp]

private structure OrbitIter (i W : ℕ) (a : OrbitInput n) (s : RMState (Rn n) n) : Prop where
  progress : OrbitProgress i W a s
  dst : s.reg (rDst n) = (stp a.tab (orb a.tab a.start i)).1
  moves : ∀ h : Fin (n + 1),
    s.reg (rMv n h.val) = ((stp a.tab (orb a.tab a.start i)).2 h).val
  count : s.reg (rCt n) = codeQ a.e - i
  lt : i < codeQ a.e

private theorem orbitIterRight {i W : ℕ} {a : OrbitInput n} {s : RMState (Rn n) n}
    (h : OrbitIter i W a s) (j : Fin (n + 1)) :
    (dpE n j.val).2.eval s.reg = dpA a.tab a.start j (i + 1) := by
  simp only [dpE, Ex.eval, h.progress.right j, h.progress.running, h.moves j, dpA]
  split <;> simp

private theorem orbitIterLeft {i W : ℕ} {a : OrbitInput n} {s : RMState (Rn n) n}
    (h : OrbitIter i W a s) (j : Fin (n + 1)) :
    (dnE n j.val).2.eval s.reg = dnA a.tab a.start j (i + 1) := by
  simp only [dnE, Ex.eval, h.progress.left j, h.progress.running, h.moves j, dnA]
  split <;> simp

private theorem orbitIterFlag {i W : ℕ} {a : OrbitInput n} {s : RMState (Rn n) n}
    (h : OrbitIter i W a s) :
    (zE n).2.eval s.reg = if perA a.tab a.start (i + 1) = 0 then 1 else 0 := by
  simp only [zE, Ex.neq, Ex.eval, h.progress.running, h.progress.saved, h.dst, perA]
  change ((if perA a.tab a.start i = 0 then 1 else 0) *
    (1 - (1 - ((orb a.tab a.start (i + 1) - a.start) +
      (a.start - orb a.tab a.start (i + 1)))))) = _
  rw [orbitRunningNext]
  by_cases he : perA a.tab a.start i = 0 ∧ orb a.tab a.start (i + 1) = a.start
  · simp [he]
  · simp [he]

private theorem orbitIterBound {i W : ℕ} {a : OrbitInput n} {s : RMState (Rn n) n}
    (h : OrbitIter i W a s) {p : Fin (Rn n) × Ex (Rn n)} (hp : p ∈ orbLst n) :
    p.2.eval s.reg ≤ a.Z := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hqZ : codeQ a.e ≤ a.Z := by
    have hcount := h.progress.frame.reg 5 (by omega) (by simp [OrbitWork, OrbitWrites, LkT])
    rw [← h.progress.pre.count, ← hcount]
    exact h.progress.frame.good.hb _ (orbitSmall (by omega) (by omega) (by omega) (by omega))
  rcases orbLst_mem.mp hp with ⟨j, hj, rfl | rfl⟩ | rfl | rfl
  · rw [orbitIterRight h ⟨j, hj⟩]
    exact (dpA_le _ _ _ _).trans ((Nat.succ_le_of_lt h.lt).trans hqZ)
  · rw [orbitIterLeft h ⟨j, hj⟩]
    exact (dnA_le _ _ _ _).trans ((Nat.succ_le_of_lt h.lt).trans hqZ)
  · exact h.progress.frame.good.hb _ (orbitSmall (by omega) (by omega) (by omega) (by omega))
  · rw [orbitIterFlag h]
    have := h.progress.frame.good.hZ
    split <;> omega

private theorem orbitIterate (B : ℕ) :
    RT (S := n) (α := OrbitInput n × ℕ) B
      (fun W _ p s => OrbitIter p.2 W p.1 s)
      (fun W _ p s => OrbitProgress (p.2 + 1) W p.1 s ∧ s.reg (rCt n) = codeQ p.1.e - p.2) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  refine RT.stage (fun p : OrbitInput n × ℕ => p.1.Z) (orbLst n) orbitIterGood orbLst_ind ?_ ?_
  · intro W M p s hs h
    exact ⟨h.progress.frame.good, fun _ hp => orbitIterOk h.progress.frame.good hp⟩
  · intro W M p s hs h
    have frame := h.progress.frame.asg orbitIterGood orbLst_ind
      (fun p hm => by
        obtain ⟨i, hi, he, _, hn⟩ := orbitIterWrite hm
        rw [he]
        exact rg_ne hi (by omega) hn)
      (fun p hm _ => orbitIterBound h hm)
      (fun p hm => by
        obtain ⟨i, hi, he, hw, _⟩ := orbitIterWrite hm
        exact ⟨i, hi, he, Or.inl hw⟩)
    have get := asgRun_mem (orbLst n) s.reg orbLst_ind
    have preserve (i : ℕ) (hi : i < Rn n) (h0 : i ≠ 0) (h59 : i ≠ 59) (h80 : i < 80) :
        asgRun (orbLst n) s.reg (rg n i) = s.reg (rg n i) := by
      refine asgRun_not _ _ _ (fun a ha => ?_)
      rcases orbLst_mem.mp ha with ⟨j, hj, rfl | rfl⟩ | rfl | rfl <;>
        exact rg_ne (by omega) hi (by omega)
    refine ⟨⟨h.progress.pre, frame, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact (preserve 60 (by omega) (by omega) (by omega) (by omega)).trans h.progress.saved
    · exact (preserve 7 (by omega) (by omega) (by omega) (by omega)).trans h.progress.view
    · exact (get (sE n) (orbLst_mem.mpr (Or.inr (Or.inl rfl)))).trans h.dst
    · exact (get (zE n) (orbLst_mem.mpr (Or.inr (Or.inr rfl)))).trans (orbitIterFlag h)
    · intro j
      exact (get (dpE n j.val) (orbLst_mem.mpr (Or.inl ⟨j.val, j.isLt, Or.inl rfl⟩))).trans
        (orbitIterRight h j)
    · intro j
      exact (get (dnE n j.val) (orbLst_mem.mpr (Or.inl ⟨j.val, j.isLt, Or.inr rfl⟩))).trans
        (orbitIterLeft h j)
    · exact (preserve 61 (by omega) (by omega) (by omega) (by omega)).trans h.count

private theorem OrbitPre.valid {a : OrbitInput n} (h : OrbitPre a) : a.tab.Valid := by
  apply codeTab_valid
  rw [← h.count]
  exact h.lookup.1

private theorem OrbitProgress.lookupFrame {i W : ℕ} {a : OrbitInput n}
    {s s' : RMState (Rn n) n} (h : OrbitProgress i W a s)
    (hf : FrameT n W a.Z LkT (fun _ => False) s s') : OrbitProgress i W a s' := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have frame := (h.frame.trans hf).mono (T' := OrbitWork) (J' := fun _ => False) (fun k hk => by
    rcases hk with hk | hk
    · exact hk
    · exact Or.inr (Or.inl hk)) (fun j hj => hj.elim id id)
  refine ⟨h.pre, frame, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hf.reg 60 (by omega) (by simp [LkT])).trans h.saved
  · exact (hf.reg 7 (by omega) (by simp [LkT])).trans h.view
  · exact (hf.reg 0 (by omega) (by simp [LkT])).trans h.state
  · exact (hf.reg 59 (by omega) (by simp [LkT])).trans h.running
  · intro j
    have hj := j.isLt
    exact (hf.reg (80 + 8 * j.val + 5) (by omega) (by unfold LkT; omega)).trans (h.right j)
  · intro j
    have hj := j.isLt
    exact (hf.reg (80 + 8 * j.val + 6) (by omega) (by unfold LkT; omega)).trans (h.left j)

private theorem orbitBody (B : ℕ) :
    RT (S := n) (α := OrbitInput n × ℕ) B
      (fun W _ p s => OrbitProgress p.2 W p.1 s ∧ s.reg (rCt n) = codeQ p.1.e - p.2 ∧
        p.2 < codeQ p.1.e)
      (fun W _ p s => OrbitProgress (p.2 + 1) W p.1 s ∧ s.reg (rCt n) = codeQ p.1.e - p.2) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  obtain ⟨clook, hlook⟩ := lookReg (n := n) B
  obtain ⟨citer, hiter⟩ := orbitIterate (n := n) B
  refine ⟨.seq clook citer, ?_⟩
  rintro W M ⟨a, i⟩ s hs ⟨hi, hcount, hlt⟩
  have hpre := hi.pre
  have hcode := (hi.frame.reg 4 (by omega) (by simp [OrbitWork, OrbitWrites, LkT])).trans hpre.code
  have hq := (hi.frame.reg 5 (by omega) (by simp [OrbitWork, OrbitWrites, LkT])).trans hpre.count
  obtain ⟨s', ⟨hf, hreg⟩, hex⟩ :=
    hlook W M ⟨s, a.Z⟩ s hs ⟨rfl, hi.frame.good, orbitLookup hpre hi.frame⟩
  obtain ⟨F, _, _, _⟩ := exists_period hpre.valid hpre.history
  have hdefined := F.hf i
  rw [(frun_orb F i).1] at hdefined
  have hout := lkF_spec (s.reg, a.Z) a.e (orb a.tab a.start i) (fun _ => 1)
    hcode hq hi.state hi.view hpre.valid.1
  have hstep : fS a.tab (orb a.tab a.start i) = some (F.σ (i + 1), F.μ i) := hdefined
  obtain ⟨hdst, hmv⟩ : s'.reg (rDst n) = (stp a.tab (orb a.tab a.start i)).1 ∧
      ∀ j : Fin (n + 1), s'.reg (rMv n j.val) = ((stp a.tab (orb a.tab a.start i)).2 j).val := by
    rcases hout with ⟨hnone, _⟩ | ⟨d, mv, hsome, _, hdst, hmv⟩
    · have hn : fS a.tab (orb a.tab a.start i) = none := hnone
      rw [hn] at hstep
      contradiction
    · have he : fS a.tab (orb a.tab a.start i) = some (d, mv) := hsome
      have hstp : stp a.tab (orb a.tab a.start i) = (d, mv) := by
        simp [stp, he]
      rw [hreg, hstp]
      exact ⟨hdst, hmv⟩
  have hcount' := (hf.reg 61 (by omega) (by simp [LkT])).trans hcount
  obtain ⟨s'', hw, he⟩ := hiter W M (a, i) s' (rm_exec_inv hex hs)
    ⟨hi.lookupFrame hf, hdst, hmv, hcount', hlt⟩
  exact ⟨s'', hw, RMExec.seq hex he⟩

private theorem orbitCounter {i W : ℕ} {a : OrbitInput n} {s : RMState (Rn n) n}
    {v : ℕ} (h : OrbitProgress i W a s) (hv : v ≤ codeQ a.e) :
    OrbitProgress i W a (s.setReg (rCt n) v) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  have hq := (h.frame.reg 5 (by omega) (by simp [OrbitWork, OrbitWrites, LkT])).trans h.pre.count
  have hqZ : codeQ a.e ≤ a.Z := by
    rw [← hq]
    exact h.frame.good.hb _ (orbitSmall (by omega) (by omega) (by omega) (by omega))
  have hkeep (j : ℕ) (hj : j < Rn n) (hne : j ≠ 61) :
      (s.setReg (rCt n) v).reg (rg n j) = s.reg (rg n j) :=
    Function.update_of_ne (rg_ne hj (by omega) hne) _ _
  refine ⟨h.pre, h.frame.setReg (i := 61) (by omega) (by omega) (by omega)
    (by simp [OrbitWork, OrbitWrites]) (hv.trans hqZ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hkeep 60 (by omega) (by omega)).trans h.saved
  · exact (hkeep 7 (by omega) (by omega)).trans h.view
  · exact (hkeep 0 (by omega) (by omega)).trans h.state
  · exact (hkeep 59 (by omega) (by omega)).trans h.running
  · intro j
    have hj := j.isLt
    exact (hkeep (80 + 8 * j.val + 5) (by omega) (by omega)).trans (h.right j)
  · intro j
    have hj := j.isLt
    exact (hkeep (80 + 8 * j.val + 6) (by omega) (by omega)).trans (h.left j)

private theorem orbitRestore (B : ℕ) :
    RT (S := n) B
      (fun W _ (a : OrbitInput n) s => OrbitProgress (codeQ a.e) W a s ∧ s.reg (rCt n) = 0)
      (fun W _ a s => FrameT n W a.Z OrbitWrites (fun _ => False) a.entry s ∧
        ∀ j : Fin (n + 1), (s.reg (rDp n j.val) : ℤ) - s.reg (rDn n j.val) = hdr a.tab a.start j) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  refine RT.assign (registerEnv n) (rS n) (.reg (rOS n))
    (regsOk_reg _ (orbitPlain (by omega) (by omega))) (by change 1 ≤ 12; decide)
    (orbitPlain (i := 0) (by omega) (by omega)).1 ?_ ?_
  · intro W M a s hs h
    exact ⟨h.1.frame.good.hc, hs.1 _⟩
  · intro W M a s hs h
    have h := h.1
    have hkeep (j : ℕ) (hj : j < Rn n) (hne : j ≠ 0) :
        (s.setReg (rS n) (s.reg (rOS n))).reg (rg n j) = s.reg (rg n j) :=
      Function.update_of_ne (rg_ne hj (by omega) hne) _ _
    have hZ : s.reg (rOS n) ≤ a.Z :=
      h.frame.good.hb _ (orbitSmall (by omega) (by omega) (by omega) (by omega))
    refine ⟨⟨h.frame.good.upd (orbitPlain (by omega) (by omega)) (rg_ne (by omega) (by omega) (by omega)) hZ,
      ?_, fun j hj => h.frame.slot j hj⟩, ?_⟩
    · intro j hj hn
      by_cases hzero : j = 0
      · subst j
        simpa only [Ex.eval, RMState.setReg, Function.update_self] using h.saved
      · exact (hkeep j hj hzero).trans (h.frame.reg j hj (fun hh => hh.elim hzero hn))
    · obtain ⟨F, hp, hq, hret⟩ := exists_period h.pre.valid h.pre.history
      have hr : orb a.tab a.start (jper a.tab a.start) = a.start :=
        (frun_orb F _).1.symm.trans hret
      intro j
      have hj := j.isLt
      simp only [Ex.eval]
      rw [hkeep (80 + 8 * j.val + 5) (by omega) (by omega),
        hkeep (80 + 8 * j.val + 6) (by omega) (by omega), h.right j, h.left j]
      exact drift_final hq hp hr j

/-- Compute each head's displacement over the first return to the initial all-letter state.
All slots and all registers outside `OrbitWrites` are preserved, including the state and code. -/
theorem orbitReg (B : ℕ) :
    RT (S := n) B
      (fun W _ (a : OrbitInput n) s => s = a.entry ∧ Good n W a.Z s.reg ∧ OrbitPre a)
      (fun W _ a s => FrameT n W a.Z OrbitWrites (fun _ => False) a.entry s ∧
        ∀ j : Fin (n + 1), (s.reg (rDp n j.val) : ℤ) - s.reg (rDn n j.val) =
          hdr (codeTab (n + 1) a.e) (a.entry.reg (rS n)) j) :=
  RT.seq (orbitInit B) (RT.seq
    (RT.iterN (rCt n) (fun a : OrbitInput n => codeQ a.e)
      (fun i W _ a s => OrbitProgress i W a s)
      (fun _ _ _ _ _ _ h hv => orbitCounter h hv) (orbitBody B)) (orbitRestore B))

/-- A represented configuration on the all-letter orbit retains its representation
while the orbit loop writes the per-head displacement registers. -/
theorem orbitReg_of_rep (B : ℕ) :
    RT (S := n) B
      (fun W M (a : Gh n) s => Rep n W a.Z a.e (B * M) a.st s ∧
        Lookback (codeTab (n + 1) a.e) a.st.s)
      (fun W M a s => Rep n W a.Z a.e (B * M) a.st s ∧
        ∀ j : Fin (n + 1), (s.reg (rDp n j.val) : ℤ) - s.reg (rDn n j.val) =
          hdr (codeTab (n + 1) a.e) a.st.s j) := by
  obtain ⟨c, hc⟩ := orbitReg (n := n) B
  refine ⟨c, ?_⟩
  rintro W M a s hs ⟨hrep, hl⟩
  have hlk : LkP n a.Z s.reg := by
    unfold LkP
    rw [hrep.rq]
    exact ⟨hrep.hq0, hrep.hz1, hrep.hz2, hrep.hz3⟩
  have hpre : OrbitPre ⟨s, a.e, a.Z⟩ := by
    refine ⟨hrep.re0, hrep.rq, hlk, ?_⟩
    change Lookback (codeTab (n + 1) a.e) (s.reg (rS n))
    rw [hrep.rs]
    exact hl
  obtain ⟨t, ⟨hf, hd⟩, he⟩ := hc W M ⟨s, a.e, a.Z⟩ s hs ⟨rfl, hrep.good, hpre⟩
  refine ⟨t, ⟨hrep.frame t (funext fun j => hf.slot j (by simp)) ?_ hf.good, ?_⟩, he⟩
  · intro i hi hk
    exact hf.reg i hi (by unfold OrbitWrites LkT; omega)
  · change ∀ j : Fin (n + 1), (t.reg (rDp n j.val) : ℤ) - t.reg (rDn n j.val) =
      hdr (codeTab (n + 1) a.e) (s.reg (rS n)) j at hd
    rw [hrep.rs] at hd
    exact hd


end Agafonov.Holzer.Alg
