module
public import Agafonov.Holzer.UnaryAlgWinSign
public import Agafonov.Holzer.UnaryAlgStage
@[expose] public section

/-!
# Comparing two drifting heads (Theorem 17, winner selection)

A location is either a physical slot or the virtual anchor. Its coordinate is the slot
value or the anchor offset. Each relative distance is either this coordinate or its
complement in the slot modulus. The two distances are cross-multiplied by the drift
magnitudes in one affine pass, with the anchor term evaluated in registers.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n : ℕ}

/-- The coordinate stored for a physical slot or the virtual anchor. -/
def winCoord (s : RMState (Rn n) n) (u : Option (Fin n)) : ℕ :=
  u.elim (s.reg (rE n)) s.slot

/-- Distance to the approached marker in the chosen orientation. -/
def winDist (N x : ℕ) (rev : Bool) : ℕ := if rev then N - x else x

/-- The affine-pass capacity for comparing magnitudes `a` and `b`. The first coordinate
is weighted by `b`, the second by `a`. Each Boolean records whether the coordinate is in a slot. -/
def winPairCap (B q e a b : ℕ) (u v : Bool) : ℕ :=
  let S := (if u then b else 0) + (if v then a else 0)
  let K := S + (a + b) * (q + 1) + (if u then 0 else b * e) + (if v then 0 else a * e)
  (S + K + 2) * B + 2 * K

/-- The coefficient and shift registers used as comparison inputs. -/
def WinPairStage (r : Fin (Rn n)) : Prop :=
  (33 ≤ r.val ∧ r.val ≤ 38) ∨ (62 ≤ r.val ∧ r.val ≤ 63)

/-- The registers a comparison may change. -/
def WinPairWrites (n : ℕ) (r : Fin (Rn n)) : Prop :=
  WinPairStage r ∨ r = rWinTest n ∨ ∃ i, r = Lr n i

private inductive PairCoeff where
  | firstPos | firstNeg | secondPos | secondNeg
  | constPos | constNeg | shiftPos | shiftNeg
  deriving DecidableEq

private def PairCoeff.index : PairCoeff → ℕ
  | .firstPos => 33
  | .firstNeg => 34
  | .secondPos => 35
  | .secondNeg => 36
  | .constPos => 37
  | .constNeg => 38
  | .shiftPos => 62
  | .shiftNeg => 63

private def pairCoeffs : List PairCoeff :=
  [.firstPos, .firstNeg, .secondPos, .secondNeg, .constPos, .constNeg, .shiftPos, .shiftNeg]

private def pairReg (n : ℕ) (i : PairCoeff) : Fin (Rn n) :=
  rg n i.index

private theorem pairReg_lt (i : PairCoeff) : i.index < Rn n := by
  cases i <;> exact rn_lt n (by decide)

private theorem pairReg_plain (i : PairCoeff) : (registerEnv n).Plain (pairReg n i) :=
  plain_ge (pairReg_lt i) (by cases i <;> decide)

private theorem pairReg_inj (i j : PairCoeff) (h : pairReg n i = pairReg n j) : i = j := by
  have he := rg_inj (pairReg_lt i) (pairReg_lt j) h
  cases i <;> cases j <;> simp_all [PairCoeff.index]

private theorem pairReg_staged (i : PairCoeff) : WinPairStage (pairReg n i) := by
  unfold WinPairStage pairReg
  rw [rg_val (pairReg_lt i)]
  cases i <;> decide

private theorem pairReg_sep {k : ℕ} (hk : k < 33) (i : PairCoeff) :
    rg n k ≠ pairReg n i := by
  intro he
  have hs := pairReg_staged (n := n) i
  rw [← he] at hs
  unfold WinPairStage at hs
  rw [rg_val (by omega)] at hs
  omega

private def pairExpr (n : ℕ) (a b : Ex (Rn n)) (u v ru rv : Bool) (i : PairCoeff) : Ex (Rn n) :=
  let zero : Ex (Rn n) := .const 0
  let q := Ex.add (.reg (rQ n)) (.const 1)
  let e := Ex.reg (rE n)
  let up := if ru then zero else b
  let um := if ru then b else zero
  let vp := if rv then a else zero
  let vm := if rv then zero else a
  match i with
  | .firstPos => if u then up else vp
  | .firstNeg => if u then um else vm
  | .secondPos => if u && v then vp else zero
  | .secondNeg => if u && v then vm else zero
  | .constPos => .add (.add (.mul a q) (if u then zero else .mul up e))
      (if v then zero else .mul vp e)
  | .constNeg => .add (.add (.mul b q) (if u then zero else .mul um e))
      (if v then zero else .mul vm e)
  | .shiftPos => um
  | .shiftNeg => vp

private def pairList (n : ℕ) (a b : Ex (Rn n)) (u v ru rv : Bool) :
    List (Fin (Rn n) × Ex (Rn n)) :=
  pairCoeffs.map fun i => (pairReg n i, pairExpr n a b u v ru rv i)

private theorem pairExpr_mem {a b : Ex (Rn n)} {r : Fin (Rn n)} {u v ru rv : Bool} {i : PairCoeff}
    (h : r ∈ (pairExpr n a b u v ru rv i).regs) :
    r ∈ a.regs ∨ r ∈ b.regs ∨ r = rQ n ∨ r = rE n := by
  cases i <;> cases u <;> cases v <;> cases ru <;> cases rv <;>
    simp [pairExpr, Ex.regs] at h <;> tauto

private theorem pairExpr_dep (a b : Ex (Rn n)) (u v ru rv : Bool) (i : PairCoeff)
    (ha : a.dep ≤ 4) (hb : b.dep ≤ 4) :
    (pairExpr n a b u v ru rv i).dep ≤ (registerEnv n).D := by
  cases i <;> cases u <;> cases v <;> cases ru <;> cases rv <;>
    simp [pairExpr, Ex.dep, envR_D] <;> omega

private theorem pairList_ind (a b : Ex (Rn n)) (u v ru rv : Bool)
    (ha : ∀ r ∈ a.regs, ¬ WinPairStage r) (hb : ∀ r ∈ b.regs, ¬ WinPairStage r) :
    AsgInd (pairList n a b u v ru rv) := by
  have key : ∀ (l : List PairCoeff), l.Nodup →
      AsgInd (l.map fun i => (pairReg n i, pairExpr n a b u v ru rv i)) := by
    intro l hl
    induction l with
    | nil => trivial
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      refine ⟨?_, ?_, ih hl⟩
      · intro p hp he
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        exact hi (pairReg_inj j i he ▸ hj)
      · intro p hp hr
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
        rcases pairExpr_mem hr with h | h | h | h
        · exact ha _ h (pairReg_staged i)
        · exact hb _ h (pairReg_staged i)
        · exact pairReg_sep (k := 5) (by omega) i h.symm
        · exact pairReg_sep (k := 2) (by omega) i h.symm
  exact key _ (by simp [pairCoeffs])

private theorem pairList_good (a b : Ex (Rn n)) (u v ru rv : Bool)
    (ha : (registerEnv n).RegsOk a) (hb : (registerEnv n).RegsOk b)
    (hda : a.dep ≤ 4) (hdb : b.dep ≤ 4) :
    AsgGood (registerEnv n) (pairList n a b u v ru rv) := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
  have hd := pairReg_plain (n := n) i
  refine ⟨?_, pairExpr_dep a b u v ru rv i hda hdb, hd.1, hd.2.1, hd.2.2⟩
  intro r hr
  rcases pairExpr_mem hr with h | h | rfl | rfl
  · exact ha _ h
  · exact hb _ h
  · exact plain_lt (by omega)
  · exact plain_lt (by omega)

/-- Inputs and exact affine-pass capacity for one comparison. -/
structure WinPairPre (B W M w : ℕ) (u v : Option (Fin n)) (ru rv : Bool)
    (a b : Ex (Rn n)) (s : RMState (Rn n) n) : Prop where
  clean : Ex.Clean (registerEnv n) 0 s.reg
  base : 2 ≤ B
  width : 0 < w
  widthReg : s.reg (rWd n) = w
  modulus : M = B ^ (w - 1)
  coordU : winCoord s u < B ^ w
  coordV : winCoord s v < B ^ w
  farU : s.reg (rQ n) + 1 ≤ winDist (B ^ w) (winCoord s u) ru
  farV : s.reg (rQ n) + 1 ≤ winDist (B ^ w) (winCoord s v) rv
  okU : a.ok W s.reg
  okV : b.ok W s.reg
  driftU : 0 < a.eval s.reg
  driftV : 0 < b.eval s.reg
  capacity : winPairCap B (s.reg (rQ n)) (s.reg (rE n)) (a.eval s.reg) (b.eval s.reg)
      u.isSome v.isSome ≤ W

/-- The first head has strictly smaller distance divided by its drift magnitude. -/
def WinPairLess (B w : ℕ) (u v : Option (Fin n)) (ru rv : Bool) (a b : Ex (Rn n))
    (s : RMState (Rn n) n) : Prop :=
  (winDist (B ^ w) (winCoord s u) ru - (s.reg (rQ n) + 1)) * b.eval s.reg <
    (winDist (B ^ w) (winCoord s v) rv - (s.reg (rQ n) + 1)) * a.eval s.reg

private theorem pairExpr_ok {B W M w : ℕ} {u v : Option (Fin n)} {ru rv : Bool}
    {a b : Ex (Rn n)} {s : RMState (Rn n) n} (h : WinPairPre B W M w u v ru rv a b s)
    (hr : ∀ r, s.reg r ≤ W) (i : PairCoeff) :
    (pairExpr n a b u.isSome v.isSome ru rv i).ok W s.reg := by
  let A := a.eval s.reg
  let D := b.eval s.reg
  let Q := s.reg (rQ n) + 1
  let E := s.reg (rE n)
  have hq : Q ≤ A * Q := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right Q h.driftU
  have hcap := h.capacity
  unfold winPairCap at hcap
  change (_ + _ + 2) * B + 2 * (_ + (A + D) * Q + _ + _) ≤ W at hcap
  rw [Nat.add_mul A D Q] at hcap
  have hk : A * Q + D * Q + (if u.isSome then 0 else D * E) +
      (if v.isSome then 0 else A * E) ≤ W := by
    dsimp only [A, D, Q, E] at hcap ⊢
    omega
  have hQ : Q ≤ W := by
    calc Q ≤ A * Q := hq
      _ ≤ W := by omega
  have hq0 : s.reg (rQ n) ≤ W := hr _
  have he : E ≤ W := hr _
  have hOne : 1 ≤ W := by unfold Q at hQ; omega
  have hA := h.okU
  have hD := h.okV
  generalize hu : u.isSome = U at hk ⊢
  generalize hv : v.isSome = V at hk ⊢
  clear hcap
  dsimp only [A, D, Q, E] at hk hQ he
  cases i <;> cases U <;> cases V <;> cases ru <;> cases rv <;>
    simp [pairExpr, Ex.ok, Ex.eval, hA, hD, hq0, hOne] at hk ⊢ <;>
    omega

private theorem pairStage_reads (a b : Ex (Rn n)) (u v ru rv : Bool)
    (ha : ∀ r ∈ a.regs, ¬ WinPairStage r) (hb : ∀ r ∈ b.regs, ¬ WinPairStage r)
    (ρ : Fin (Rn n) → ℕ) (i : PairCoeff) :
    asgRun (pairList n a b u v ru rv) ρ (pairReg n i) =
      (pairExpr n a b u v ru rv i).eval ρ :=
  asgRun_mem _ ρ (pairList_ind a b u v ru rv ha hb) _
    (List.mem_map.mpr ⟨i, by cases i <;> simp [pairCoeffs], rfl⟩)

private theorem pairStage_frame (a b : Ex (Rn n)) (u v ru rv : Bool) (ρ : Fin (Rn n) → ℕ)
    {r : Fin (Rn n)} (hr : ∀ i, r ≠ pairReg n i) :
    asgRun (pairList n a b u v ru rv) ρ r = ρ r :=
  asgRun_not _ ρ r (fun p hp he => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact hr i he.symm)

/-- The staged register values give the required affine form and exact capacity. -/
private theorem pairAlgebra {B W M w : ℕ} {u v : Option (Fin n)} {ru rv : Bool}
    {a b : Ex (Rn n)} {s : RMState (Rn n) n} (h : WinPairPre B W M w u v ru rv a b s)
    (j : Fin n) (k : Option (Fin n))
    (hjk : (u = some j ∧ v = k) ∨ (u = none ∧ v = some j ∧ k = none))
    (ρ : Fin (Rn n) → ℕ)
    (hr : ∀ i, ρ (pairReg n i) = (pairExpr n a b u.isSome v.isSome ru rv i).eval s.reg)
    (hc : Ex.Clean (registerEnv n) 0 ρ) (hw : ρ (rWd n) = w) :
    WinSignPre B W M w j k ⟨ρ, s.slot⟩ ∧
      (winSignForm B w j k ⟨ρ, s.slot⟩ < 0 ↔ WinPairLess B w u v ru rv a b s) := by
  let A := a.eval s.reg
  let D := b.eval s.reg
  let Q := s.reg (rQ n) + 1
  let N := B ^ w
  have hfU := h.farU
  have hfV := h.farV
  have hxU := h.coordU
  have hxV := h.coordV
  have hcap := h.capacity
  have hp := hr .firstPos
  have hm := hr .firstNeg
  have hp' := hr .secondPos
  have hm' := hr .secondNeg
  have hcp := hr .constPos
  have hcm := hr .constNeg
  have hsp := hr .shiftPos
  have hsm := hr .shiftNeg
  change ρ (rA1P n) = _ at hp
  change ρ (rA1M n) = _ at hm
  change ρ (rA2P n) = _ at hp'
  change ρ (rA2M n) = _ at hm'
  change ρ (rC0P n) = _ at hcp
  change ρ (rC0M n) = _ at hcm
  change ρ (rWinShiftPos n) = _ at hsp
  change ρ (rWinShiftNeg n) = _ at hsm
  refine ⟨⟨hc, h.base, h.width, hw, h.modulus, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases hjk with ⟨rfl, _⟩ | ⟨_, rfl, _⟩
    · exact hxU
    · exact hxV
  · intro i hi
    rcases hjk with ⟨_, he⟩ | ⟨_, _, rfl⟩
    · subst v
      cases k with
      | none => simp at hi
      | some l =>
        have e : l = i := by simpa using hi
        subst i
        exact hxV
    · simp at hi
  · intro hk
    subst k
    rcases hjk with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ <;>
      exact ⟨hp', hm'⟩
  · unfold AffCap Kv
    simp only [hp, hm, hp', hm', hcp, hcm]
    rcases hjk with ⟨rfl, he⟩ | ⟨rfl, rfl, rfl⟩
    · subst k
      cases v <;> cases ru <;> cases rv <;>
        simp only [Option.isSome, pairExpr, Ex.eval, winPairCap, Bool.true_and,
          Bool.false_eq_true, ite_false, ite_true, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hcap ⊢ <;>
        convert hcap using 1 <;> ring
    · cases ru <;> cases rv <;>
        simp only [Option.isSome, pairExpr, Ex.eval, winPairCap, Bool.false_and,
          Bool.false_eq_true, ite_false, ite_true, Nat.zero_mul, Nat.add_zero, Nat.zero_add] at hcap ⊢ <;>
        convert hcap using 1 <;> ring
  · unfold Kv
    simp only [hp, hm, hp', hm', hcp, hcm, hsp]
    have hle := Nat.mul_le_mul_left (b.eval s.reg) (Nat.succ_pos (s.reg (rQ n)))
    rw [Nat.mul_one] at hle
    change b.eval s.reg ≤ b.eval s.reg * (s.reg (rQ n) + 1) at hle
    rcases hjk with ⟨rfl, he⟩ | ⟨rfl, rfl, rfl⟩
    · subst k
      cases v <;> cases ru <;> cases rv <;> simp [pairExpr, Ex.eval] <;> omega
    · cases ru <;> cases rv <;> simp [pairExpr, Ex.eval] <;> omega
  · unfold Kv
    simp only [hp, hm, hp', hm', hcp, hcm, hsm]
    have hle := Nat.mul_le_mul_left (a.eval s.reg) (Nat.succ_pos (s.reg (rQ n)))
    rw [Nat.mul_one] at hle
    change a.eval s.reg ≤ a.eval s.reg * (s.reg (rQ n) + 1) at hle
    rcases hjk with ⟨rfl, he⟩ | ⟨rfl, rfl, rfl⟩
    · subst k
      cases v <;> cases ru <;> cases rv <;> simp [pairExpr, Ex.eval] <;> omega
    · cases ru <;> cases rv <;> simp [pairExpr, Ex.eval] <;> omega
  · unfold winSignForm affF WinPairLess
    simp only [hp, hm, hp', hm', hcp, hcm, hsp, hsm]
    change _ < 0 ↔ (winDist N (winCoord s u) ru - Q) * D <
      (winDist N (winCoord s v) rv - Q) * A
    rw [← Int.ofNat_lt, Nat.cast_mul, Nat.cast_mul, Int.ofNat_sub hfU, Int.ofNat_sub hfV]
    have hN : (N : ℤ) = (B : ℤ) ^ w := by exact_mod_cast (show N = B ^ w from rfl)
    rw [← hN]
    have hdist (x : ℕ) (rx : Bool) (hx : x ≤ N) :
        (winDist N x rx : ℤ) = if rx then (N : ℤ) - x else x := by
      cases rx
      · rfl
      · exact Int.ofNat_sub hx
    rw [hdist _ _ hxU.le, hdist _ _ hxV.le]
    rcases hjk with ⟨rfl, he⟩ | ⟨rfl, rfl, rfl⟩
    · subst k
      cases v <;> cases ru <;> cases rv <;>
        simp [pairExpr, Ex.eval, winCoord] <;>
        dsimp only [A, D, Q] <;>
        constructor <;> intro hlt <;> nlinarith only [hlt]
    · cases ru <;> cases rv <;>
        simp [pairExpr, Ex.eval, winCoord] <;>
        dsimp only [A, D, Q] <;>
        constructor <;> intro hlt <;> nlinarith only [hlt]

/-- Compare two distinct locations and leave the slots and all registers outside the
declared comparison scratch block unchanged. -/
theorem winPair (B : ℕ) (u v : Option (Fin n)) (ru rv : Bool) (a b : Ex (Rn n))
    (hne : u ≠ v) (pa : (registerEnv n).RegsOk a) (pb : (registerEnv n).RegsOk b)
    (da : a.dep ≤ 4) (db : b.dep ≤ 4)
    (ha : ∀ r ∈ a.regs, ¬ WinPairStage r) (hb : ∀ r ∈ b.regs, ¬ WinPairStage r) :
    RT B (fun W M (g : ℕ × RMState (Rn n) n) s =>
      s = g.2 ∧ WinPairPre B W M g.1 u v ru rv a b s)
      (fun _ _ g s => (0 < s.reg (rWinTest n) ↔ WinPairLess B g.1 u v ru rv a b g.2) ∧
        Ex.Clean (registerEnv n) 0 s.reg ∧ s.slot = g.2.slot ∧
        ∀ r, ¬ WinPairWrites n r → s.reg r = g.2.reg r) := by
  obtain ⟨j, k, hjk, hj⟩ : ∃ (j : Fin n) (k : Option (Fin n)),
      ((u = some j ∧ v = k) ∨ (u = none ∧ v = some j ∧ k = none)) ∧ j ∉ k := by
    cases u with
    | none =>
      cases v with
      | none => exact (hne rfl).elim
      | some j => exact ⟨j, none, Or.inr ⟨rfl, rfl, rfl⟩, by simp⟩
    | some j =>
      refine ⟨j, v, Or.inl ⟨rfl, rfl⟩, ?_⟩
      cases v with
      | none => simp
      | some i => simpa [eq_comm] using (fun e : j = i => hne (congrArg some e))
  let l := pairList n a b u.isSome v.isSome ru rv
  let stage := fun (ρ : Fin (Rn n) → ℕ) => asgRun l ρ
  have hg := pairList_good a b u.isSome v.isSome ru rv pa pb da db
  have hi := pairList_ind a b u.isSome v.isSome ru rv ha hb
  have hs : RT B (fun W M (g : ℕ × RMState (Rn n) n) s =>
      s = g.2 ∧ WinPairPre B W M g.1 u v ru rv a b s)
      (fun W M g s => s = ⟨stage g.2.reg, g.2.slot⟩ ∧ WinPairPre B W M g.1 u v ru rv a b g.2) := by
    refine RT.ofRun (asgCmd (registerEnv n) l) (fun _ _ _ => stage) ?_ ?_
    · intro W M g s hI h
      refine asg_run (registerEnv n) l s.reg hg h.2.clean (asgOk_of_ind W l _ hi ?_)
      intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact pairExpr_ok h.2 hI.1 i
    · rintro W M g s _ ⟨rfl, h⟩
      exact ⟨rfl, h⟩
  refine RT.seq hs ?_
  obtain ⟨c, hc⟩ := winSign B j k hj
  refine ⟨c, ?_⟩
  rintro W M g s hI ⟨rfl, h⟩
  have hread := pairStage_reads a b u.isSome v.isSome ru rv ha hb g.2.reg
  have hframe (r : Fin (Rn n)) (hr : ∀ i, r ≠ pairReg n i) :=
    pairStage_frame a b u.isSome v.isSome ru rv g.2.reg hr
  have hwd : stage g.2.reg (rWd n) = g.1 :=
    (hframe (rWd n) (pairReg_sep (k := 6) (by omega))).trans h.widthReg
  obtain ⟨hpre, hform⟩ := pairAlgebra h j k hjk _ hread (asgRun_clean _ l _ hg h.clean) hwd
  obtain ⟨s', ⟨ht, hcl, hsl, hf⟩, he⟩ := hc W M (g.1, ⟨stage g.2.reg, g.2.slot⟩) _ hI ⟨rfl, hpre⟩
  exact ⟨s', ⟨ht.trans hform, hcl, hsl, fun r hr =>
    (hf r (fun e => hr (Or.inr (Or.inl e))) (fun i e => hr (Or.inr (Or.inr ⟨i, e⟩)))).trans
      (hframe r (fun i e => hr (Or.inl (e ▸ pairReg_staged i))))⟩, he⟩

end Agafonov.Holzer.Alg
