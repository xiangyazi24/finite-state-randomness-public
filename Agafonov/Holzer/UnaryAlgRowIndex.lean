import Agafonov.Holzer.UnaryAlgPackStart
import Agafonov.Holzer.UnaryAlgDfsRowSpec
import Agafonov.Holzer.UnaryAlgLoopEntry

/-!
# Preparing the state and view of each encoder query (Holzer, Theorem 17)

The quotient and remainder of the current field index select a unique row.
The source header and packing registers survive the query.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

variable {n : ℕ}

/-- Header, packing parameters, counter, and accumulator. -/
def packKeep (i : ℕ) : Prop := i ∈ [4, 5, 6, 54, 55, 56, 68, 69]

theorem PackEnv.frame {W e : ℕ} {s t : RMState (Rn n) n} (h : PackEnv n W e s)
    (hc : Ex.Clean (envR n) 0 t.reg) (hslot : t.slot = s.slot)
    (hf : ∀ i ∈ [4, 5, 6, 54, 55, 56], t.reg (rg n i) = s.reg (rg n i)) :
    PackEnv n W e t :=
  ⟨hc, (hf 6 (by decide)).trans h.wd, (hf 4 (by decide)).trans h.code,
    (hf 5 (by decide)).trans h.sourceCount, hslot.trans h.slots,
    (hf 56 (by decide)).trans h.states, (hf 55 (by decide)).trans h.unit,
    (hf 54 (by decide)).trans h.base⟩

theorem PackEnv.upd {W e : ℕ} {s : RMState (Rn n) n} (h : PackEnv n W e s)
    {i : ℕ} (hi : i ∈ [53, 68, 69, 70, 71]) (v : ℕ) :
    PackEnv n W e (s.setReg (rg n i) v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  refine h.frame (t := s.setReg (rg n i) v)
    (clean_updP h.clean (plain_ge (by omega) (by omega)) v) rfl ?_
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  have hne : rg n j ≠ rg n i := rg_ne (by omega) (by omega) (by omega)
  exact Function.update_of_ne hne _ _

theorem rowBounds_entry {B W M e : ℕ} {s : RMState (Rn n) n} (hB : 2 ≤ B)
    (hq : 0 < codeQ e) (hs : MainLoopEntry n B W M e s) :
    DfsRows.RowBounds n W ((initScale n B * e) ^ 2) e := by
  have hr := mainLoop_entry_rep hB hq hs
  have he := hr.good.hb (rE0 n) (smallReg_rg (i := 4) (by omega) (by omega) (by omega) (by omega))
  rw [hr.re0] at he
  refine ⟨hq, hr.good.hZ, he, ?_, hr.hz1, hr.hz2, hr.hz3, hr.good.hW⟩
  change dfsNumberSize _ _ ≤ _
  rw [dfsNumberSize_eq]
  exact totalStateCount_le_sq n B e hs.1.pos

private def accessE (n : ℕ) (c : Ex (Rn n) → Ex (Rn n) → Ex (Rn n)) : Ex (Rn n) :=
  c (.reg (packIndex n)) (.const (3 ^ (n + 1)))

def splitIndex (n : ℕ) : RMCmd (Rn n) n :=
  .seq (assign (envR n) (rDfsState n) (accessE n .div))
    (assign (envR n) (rDfsView n) (accessE n .mod))

def splitState (n i : ℕ) (s : RMState (Rn n) n) : RMState (Rn n) n :=
  (s.setReg (rDfsState n) (i / 3 ^ (n + 1))).setReg (rDfsView n) (i % 3 ^ (n + 1))

theorem splitIndex_run {B W M e : ℕ} {s : RMState (Rn n) n} (hs : RMInv B W M s)
    (hp : PackEnv n W e s) (hA : 3 ^ (n + 1) ≤ W) (i : ℕ) (hi : s.reg (packIndex n) = i) :
    RMExec B W M (splitIndex n) s (splitState n i s) := by
  let A := 3 ^ (n + 1)
  have hpos : 0 < A := Nat.pow_pos (by decide)
  let x := Function.update s.reg (rDfsState n) (i / A)
  have hpi : (envR n).Plain (packIndex n) := plain_ge (by omega) (by omega)
  have ps : (envR n).Plain (rDfsState n) := plain_ge (by omega) (by omega)
  have pv : (envR n).Plain (rDfsView n) := plain_ge (by omega) (by omega)
  have h₁ := assign_run (B := B) (M := M) (S := n) (envR n) (rDfsState n) (accessE n .div)
    s.reg (by simpa [Env.RegsOk, accessE, Ex.regs] using hpi)
    (show Ex.ok W s.reg (accessE n .div) from ⟨hs.1 _, hA, hpos⟩) hp.clean
    (by change 4 ≤ 12; omega) ps.1
  have hx : x (packIndex n) = i := by
    simpa only [x, Function.update_of_ne (rg_ne (by omega) (by omega) (by omega) : packIndex n ≠ rDfsState n)] using hi
  have hiW : i ≤ W := hi ▸ hs.1 (packIndex n)
  have h₂ := assign_run (B := B) (M := M) (S := n) (envR n) (rDfsView n) (accessE n .mod)
    x (by simpa [Env.RegsOk, accessE, Ex.regs] using hpi)
    (show Ex.ok W x (accessE n .mod) from ⟨hx.le.trans hiW, hA, hpos⟩)
    (clean_updP hp.clean ps _) (by change 4 ≤ 12; omega) pv.1
  have hx' : RunR B W M (assign (envR n) (rDfsState n) (accessE n .div) : RMCmd (Rn n) n)
      s.reg x := by simpa only [accessE, Ex.eval, hi, x, A] using h₁
  have hy : RunR B W M (assign (envR n) (rDfsView n) (accessE n .mod) : RMCmd (Rn n) n)
      x (Function.update x (rDfsView n) (i % A)) := by
    simpa only [accessE, Ex.eval, hx, A] using h₂
  change RMExec B W M (splitIndex n) ⟨s.reg, s.slot⟩
    ⟨Function.update x (rDfsView n) (i % A), s.slot⟩
  exact (RunR.seq hx' hy).exec s.slot

theorem splitState_frame (s : RMState (Rn n) n) (i j : ℕ) (hj : packKeep j) :
    (splitState n i s).reg (rg n j) = s.reg (rg n j) := by
  simp only [packKeep, List.mem_cons, List.not_mem_nil, or_false] at hj
  have hState : rg n j ≠ rDfsState n := rg_ne (by omega) (by omega) (by omega)
  have hView : rg n j ≠ rDfsView n := rg_ne (by omega) (by omega) (by omega)
  change Function.update (Function.update s.reg (rDfsState n) (i / 3 ^ (n + 1)))
    (rDfsView n) (i % 3 ^ (n + 1)) (rg n j) = s.reg (rg n j)
  rw [Function.update_of_ne hView, Function.update_of_ne hState]

theorem dfsRow_keeps (i : ℕ) (hi : packKeep i) : ¬ DfsRowWrites n (rg n i) := by
  simp only [packKeep, List.mem_cons, List.not_mem_nil, or_false] at hi
  intro h
  rcases h with h | h | h | h
  · have he : i = 0 := rg_inj (by omega) (by omega) h
    omega
  · have he : i = 7 := rg_inj (by omega) (by omega) h
    omega
  · exact DfsRows.lookup_keeps_scalar (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) h
  · rw [rg_val (by omega)] at h
    omega

theorem rowAt_split (t : Tab (n + 1)) {i : ℕ} (hi : i < t.q * 3 ^ (n + 1)) :
    rowAt t i = rowEntry t (i / 3 ^ (n + 1)) (viewOfIdx (n + 1) (i % 3 ^ (n + 1))) := by
  let A := 3 ^ (n + 1)
  have ha : 0 < A := Nat.pow_pos (by decide)
  have hr := rowAt_index t ((Nat.div_lt_iff_lt_mul ha).2 hi) (viewOfIdx (n + 1) (i % A))
  rw [viewIdx_viewOfIdx (Nat.mod_lt i ha)] at hr
  have hid : i / A * A + i % A = i := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.mod_add_div]
  rw [show i / A * 3 ^ (n + 1) + i % A = i from hid] at hr
  exact hr

#print axioms PackEnv.frame
#print axioms PackEnv.upd
#print axioms rowBounds_entry
#print axioms splitIndex_run
#print axioms splitState_frame
#print axioms dfsRow_keeps
#print axioms rowAt_split

end Agafonov.Holzer.Alg
