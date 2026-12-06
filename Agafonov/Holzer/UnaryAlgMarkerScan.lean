module
public import Agafonov.Holzer.UnaryAlgRep
@[expose] public section

/-!
# Bounded inspection of a slot near a marker (Holzer, Theorem 17)

The scan consumes a scalar budget and counts the moves toward a specified
marker. It then reverses those moves, leaving the original slot values and
the measured distance in a register.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer

variable {n B W M : ℕ}

local notation "upd" => Function.update

/-- Distance to the selected marker. -/
def markerDistance (N : ℕ) (right : Bool) (x : ℕ) : ℕ :=
  if right then N - x else x

/-- A slot moved by a specified distance toward a marker. -/
def markerPosition (right : Bool) (x k : ℕ) : ℕ :=
  if right then x + k else x - k

def markerMove (j : Fin n) (right : Bool) : RMCmd (Rn n) n :=
  if right then .slotInc j else .slotDec j

private theorem markerMove_run (j : Fin n) (right : Bool) (s : RMState (Rn n) n)
    (hx : s.slot j ≤ B * M) (hd : 0 < markerDistance (B * M) right (s.slot j)) :
    RMExec B W M (markerMove j right) s (s.setSlot j (markerPosition right (s.slot j) 1)) := by
  cases right
  · exact RMExec.slotDec hd
  · exact RMExec.slotInc (by change 0 < B * M - s.slot j at hd; omega)

def markerTest (j : Fin n) (right : Bool) (hit miss : RMCmd (Rn n) n) :
    RMCmd (Rn n) n :=
  if right then .ifSlot j miss hit miss else .ifSlot j hit miss miss

private theorem markerTest_run (j : Fin n) (right : Bool) (hit miss : RMCmd (Rn n) n)
    {s t : RMState (Rn n) n} (hx : s.slot j ≤ B * M)
    (hr : RMExec B W M
      (if markerDistance (B * M) right (s.slot j) = 0 then hit else miss) s t) :
    RMExec B W M (markerTest j right hit miss) s t := by
  cases right
  · change RMExec B W M (if s.slot j = 0 then hit else miss) s t at hr
    change RMExec B W M (.ifSlot j hit miss miss) s t
    by_cases hz : s.slot j = 0
    · rw [ite_eq_left hz] at hr
      exact RMExec.ifSlot_0 hz hr
    · rw [ite_eq_right hz] at hr
      by_cases hmax : s.slot j = B * M
      · exact RMExec.ifSlot_N hmax hr
      · exact RMExec.ifSlot_m hz hmax hr
  · change RMExec B W M (if B * M - s.slot j = 0 then hit else miss) s t at hr
    change RMExec B W M (.ifSlot j miss hit miss) s t
    by_cases hmax : s.slot j = B * M
    · rw [ite_eq_left (by omega : B * M - s.slot j = 0)] at hr
      exact RMExec.ifSlot_N hmax hr
    · rw [ite_eq_right (by omega : B * M - s.slot j ≠ 0)] at hr
      by_cases hz : s.slot j = 0
      · exact RMExec.ifSlot_0 hz hr
      · exact RMExec.ifSlot_m hz hmax hr

private theorem countedExec {r : Fin (Rn n)} {c : RMCmd (Rn n) n} (k : ℕ)
    (f : ℕ → RMState (Rn n) n) (hz : (f k).reg r = 0)
    (hp : ∀ i < k, 0 < (f i).reg r)
    (hs : ∀ i < k, RMExec B W M c (f i) (f (i + 1))) :
    RMExec B W M (.whileNZ r c) (f 0) (f k) := by
  have go : ∀ m i : ℕ, i + m = k → RMExec B W M (.whileNZ r c) (f i) (f k) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      have he : i = k := by omega
      subst i
      exact RMExec.whileNZ_done hz
    | succ m ih =>
      intro i hi
      have hlt : i < k := by omega
      exact RMExec.whileNZ_step (hp i hlt) (hs i hlt) (ih (i + 1) (by omega))
  exact go k 0 (by omega)

/-- Move one slot a register-counted number of positions toward a marker. -/
def markerTravel (j : Fin n) (right : Bool) : RMCmd (Rn n) n :=
  .whileNZ (rC n) (.seq (.dec (rC n)) (markerMove j right))

/-- A move of the specified length stops at its exact destination and consumes the count. -/
theorem markerTravel_run (j : Fin n) (right : Bool) (s : RMState (Rn n) n)
    (hx : s.slot j ≤ B * M)
    (hd : s.reg (rC n) ≤ markerDistance (B * M) right (s.slot j)) :
    RMExec B W M (markerTravel j right) s
      ((s.setReg (rC n) 0).setSlot j (markerPosition right (s.slot j) (s.reg (rC n)))) := by
  let k := s.reg (rC n)
  let f := fun i => (s.setReg (rC n) (k - i)).setSlot j (markerPosition right (s.slot j) i)
  have hreg (i : ℕ) : (f i).reg (rC n) = k - i := Function.update_self _ _ _
  have hslot (i : ℕ) : (f i).slot j = markerPosition right (s.slot j) i :=
    Function.update_self _ _ _
  have hzero : f 0 = s := by
    have hpos : markerPosition right (s.slot j) 0 = s.slot j := by
      cases right <;> simp [markerPosition]
    change (s.setReg (rC n) (k - 0)).setSlot j (markerPosition right (s.slot j) 0) = s
    rw [Nat.sub_zero, s.setReg_self _ _ rfl, hpos]
    apply RMState.ext'
    · rfl
    · exact Function.update_eq_self _ _
  have hstep (i : ℕ) (hi : i < k) :
      RMExec B W M (.seq (.dec (rC n)) (markerMove j right)) (f i) (f (i + 1)) := by
    let u := (f i).setReg (rC n) ((f i).reg (rC n) - 1)
    have huv : u.slot j = markerPosition right (s.slot j) i := hslot i
    have hcap : u.slot j ≤ B * M := by
      rw [huv]
      cases right <;> simp only [markerPosition, Bool.false_eq_true, ite_false, ite_true,
        markerDistance] at hd ⊢ <;> omega
    have hpos : 0 < markerDistance (B * M) right (u.slot j) := by
      rw [huv]
      cases right <;> simp only [markerPosition, markerDistance, Bool.false_eq_true,
        ite_false, ite_true] at hd ⊢ <;> omega
    refine RMExec.seq (RMExec.dec _ _) ?_
    have hm := markerMove_run (B := B) (W := W) (M := M) j right u hcap hpos
    refine (show u.setSlot j (markerPosition right (u.slot j) 1) = f (i + 1) from ?_) ▸ hm
    have hcoord : markerPosition right (u.slot j) 1 = markerPosition right (s.slot j) (i + 1) := by
      rw [huv]
      cases right <;> simp only [markerPosition, Bool.false_eq_true, ite_false, ite_true] <;> omega
    apply RMState.ext'
    · change upd (upd s.reg (rC n) (k - i)) (rC n) ((f i).reg (rC n) - 1) =
        upd s.reg (rC n) (k - (i + 1))
      rw [hreg, Function.update_idem, show k - i - 1 = k - (i + 1) by omega]
    · change upd (upd s.slot j (markerPosition right (s.slot j) i)) j
        (markerPosition right (u.slot j) 1) =
        upd s.slot j (markerPosition right (s.slot j) (i + 1))
      rw [hcoord, Function.update_idem]
  have h := countedExec (B := B) (W := W) (M := M) k f
    (by rw [hreg, Nat.sub_self]) (fun i hi => by rw [hreg]; omega) hstep
  rw [hzero] at h
  simpa only [markerTravel, f, k, Nat.sub_self] using h

def markerScanBody (j : Fin n) (right : Bool) : RMCmd (Rn n) n :=
  .seq (.dec (rC n)) (markerTest j right .skip (.seq (markerMove j right) (.inc (rX n))))

private theorem markerScanLoop_run (j : Fin n) (right : Bool) (s : RMState (Rn n) n)
    (hx : s.slot j ≤ B * M) (hz : s.reg (rX n) = 0)
    (hk : s.reg (rC n) ≤ W) :
    let k := s.reg (rC n)
    let m := min k (markerDistance (B * M) right (s.slot j))
    RMExec B W M (.whileNZ (rC n) (markerScanBody j right)) s
      (((s.setReg (rC n) 0).setReg (rX n) m).setSlot j (markerPosition right (s.slot j) m)) := by
  let k := s.reg (rC n)
  let d := markerDistance (B * M) right (s.slot j)
  let f := fun i => ((s.setReg (rC n) (k - i)).setReg (rX n) (min i d)).setSlot j
    (markerPosition right (s.slot j) (min i d))
  have hCX : rC n ≠ rX n := rg_ne (by omega) (by omega) (by omega)
  have hc (i : ℕ) : (f i).reg (rC n) = k - i := by
    simp only [f, RMState.setReg, RMState.setSlot, Function.update_of_ne hCX, Function.update_self]
  have hdist (i : ℕ) : (f i).reg (rX n) = min i d := Function.update_self _ _ _
  have hslot (i : ℕ) : (f i).slot j = markerPosition right (s.slot j) (min i d) :=
    Function.update_self _ _ _
  have hleft (i : ℕ) : markerDistance (B * M) right ((f i).slot j) = d - min i d := by
    rw [hslot]
    cases right with
    | false => rfl
    | true =>
      change B * M - (s.slot j + min i d) = (B * M - s.slot j) - min i d
      omega
  have hcap (i : ℕ) : (f i).slot j ≤ B * M := by
    rw [hslot]
    have hm : min i d ≤ d := min_le_right _ _
    cases right <;> simp [markerPosition, markerDistance, d] at hm ⊢ <;> omega
  have hzero : f 0 = s := by
    have hpos : markerPosition right (s.slot j) 0 = s.slot j := by
      cases right <;> simp [markerPosition]
    simp only [f, Nat.sub_zero, Nat.zero_min, hpos, s.setReg_self (rC n) k rfl,
      s.setReg_self (rX n) 0 hz]
    apply RMState.ext'
    · rfl
    · exact Function.update_eq_self _ _
  have hnext (i : ℕ) (hi : i < k) :
      RMExec B W M (markerScanBody j right) (f i) (f (i + 1)) := by
    let u := (f i).setReg (rC n) ((f i).reg (rC n) - 1)
    have huSlot : u.slot j = (f i).slot j := rfl
    have huX : u.reg (rX n) = min i d := by
      change upd (f i).reg (rC n) ((f i).reg (rC n) - 1) (rX n) = _
      rw [Function.update_of_ne hCX.symm, hdist]
    have hdec : k - i - 1 = k - (i + 1) := by omega
    have hucap : u.slot j ≤ B * M := by rw [huSlot]; exact hcap i
    refine RMExec.seq (RMExec.dec _ _) (markerTest_run _ _ _ _ hucap ?_)
    have htest : markerDistance (B * M) right (u.slot j) = d - min i d := by
      rw [huSlot, hleft]
    by_cases hnear : d ≤ i
    · have hm : min i d = d := min_eq_right hnear
      have hm' : min (i + 1) d = d := min_eq_right (by omega)
      rw [ite_eq_left (by rw [htest, hm, Nat.sub_self])]
      have heq : u = f (i + 1) := by
        apply RMState.ext'
        · funext r
          by_cases hr : r = rC n
          · subst r
            exact (Function.update_self _ _ _).trans (by rw [hc, hc, hdec])
          · change upd (f i).reg (rC n) ((f i).reg (rC n) - 1) r = (f (i + 1)).reg r
            rw [Function.update_of_ne hr]
            change upd (upd s.reg (rC n) (k - i)) (rX n) (min i d) r =
              upd (upd s.reg (rC n) (k - (i + 1))) (rX n) (min (i + 1) d) r
            by_cases hr' : r = rX n
            · subst r; simp only [Function.update_self, hm, hm']
            · simp only [Function.update_of_ne hr', Function.update_of_ne hr]
        · simp only [u, f, RMState.setReg, RMState.setSlot, hm, hm']
      change RMExec B W M .skip u (f (i + 1))
      rw [heq]
      exact RMExec.skip _
    · have hm : min i d = i := min_eq_left (by omega)
      have hm' : min (i + 1) d = i + 1 := min_eq_left (by omega)
      have hd : 0 < markerDistance (B * M) right (u.slot j) := by rw [htest, hm]; omega
      rw [ite_eq_right (Nat.ne_of_gt hd)]
      let v := u.setSlot j (markerPosition right (u.slot j) 1)
      have hvX : v.reg (rX n) = i := huX.trans hm
      have hv : v.reg (rX n) < W := by rw [hvX]; omega
      have hmove := markerMove_run (B := B) (W := W) (M := M) j right u hucap hd
      refine RMExec.seq hmove ?_
      have hinc := RMExec.inc (B := B) (M := M) (s := v) hv
      refine (show v.setReg (rX n) (v.reg (rX n) + 1) = f (i + 1) from ?_) ▸ hinc
      have hcoord : markerPosition right (u.slot j) 1 = markerPosition right (s.slot j) (i + 1) := by
        rw [huSlot, hslot, hm]
        cases right <;> simp only [markerPosition, Bool.false_eq_true, ite_false, ite_true] <;> omega
      apply RMState.ext'
      · funext r
        by_cases hr : r = rX n
        · subst r
          rw [show (v.setReg (rX n) (v.reg (rX n) + 1)).reg (rX n) =
            v.reg (rX n) + 1 from Function.update_self _ _ _, hdist, hvX, hm']
        · by_cases hr' : r = rC n
          · subst r
            change upd v.reg (rX n) (v.reg (rX n) + 1) (rC n) = _
            rw [Function.update_of_ne hCX, hc]
            change upd (f i).reg (rC n) ((f i).reg (rC n) - 1) (rC n) = _
            rw [Function.update_self, hc, hdec]
          · simp only [v, u, f, RMState.setReg, RMState.setSlot,
              Function.update_of_ne hr, Function.update_of_ne hr']
      · change upd (upd s.slot j (markerPosition right (s.slot j) (min i d))) j
          (markerPosition right (u.slot j) 1) =
            upd s.slot j (markerPosition right (s.slot j) (min (i + 1) d))
        rw [hcoord, hm', Function.update_idem]
  have h := countedExec (B := B) (W := W) (M := M) k f
    (by rw [hc, Nat.sub_self]) (fun i hi => by rw [hc]; omega) hnext
  rw [hzero] at h
  simpa only [f, Nat.sub_self] using h

/-- Inspect a slot from one marker, with the travel limit in `rC`.
It writes the measured distance into `rX` and restores the slot. -/
def markerScan (j : Fin n) (right : Bool) : RMCmd (Rn n) n :=
  .seq (clearRegister (rX n)) <|
  .seq (.whileNZ (rC n) (markerScanBody j right)) <|
  .seq (assign (registerEnv n) (rC n) (.reg (rX n))) (markerTravel j (!right))

/-- Inspection consumes the travel limit and preserves the original slot array. -/
theorem markerScan_run (j : Fin n) (right : Bool) (s : RMState (Rn n) n)
    (hinv : RMInv B W M s)
    (hc : Ex.Clean (registerEnv n) 0 s.reg) :
    let m := min (s.reg (rC n)) (markerDistance (B * M) right (s.slot j))
    RMExec B W M (markerScan j right) s ((s.setReg (rC n) 0).setReg (rX n) m) := by
  let m := min (s.reg (rC n)) (markerDistance (B * M) right (s.slot j))
  let a := s.setReg (rX n) 0
  let b := ((s.setReg (rC n) 0).setReg (rX n) m)
  let u := b.setSlot j (markerPosition right (s.slot j) m)
  let v := u.setReg (rC n) m
  have hCX : rC n ≠ rX n := rg_ne (by omega) (by omega) (by omega)
  have ka : a.reg (rC n) = s.reg (rC n) := Function.update_of_ne hCX _ _
  have za : a.reg (rX n) = 0 := Function.update_self _ _ _
  have hC : (registerEnv n).Plain (rC n) := plain_ge (by omega) (by omega)
  have hX : (registerEnv n).Plain (rX n) := plain_ge (by omega) (by omega)
  have hclear : RMExec B W M (clearRegister (rX n) : RMCmd (Rn n) n) s a := by
    cases s with
    | mk reg slot => exact clrR_run (rX n) reg slot
  have hloop : RMExec B W M (.whileNZ (rC n) (markerScanBody j right)) a u := by
    have h := markerScanLoop_run (B := B) (W := W) (M := M) j right a (hinv.2 j) za
      (by rw [ka]; exact hinv.1 _)
    change RMExec B W M _ _ (((a.setReg (rC n) 0).setReg (rX n)
      (min (a.reg (rC n)) (markerDistance (B * M) right (s.slot j)))).setSlot j _) at h
    -- The second write to `rX` subsumes the initial clear.
    have heq (x y : ℕ) :
        ((a.setReg (rC n) 0).setReg (rX n) x).setSlot j y =
          (((s.setReg (rC n) 0).setReg (rX n) x).setSlot j y) := by
      apply RMState.ext'
      · funext r
        by_cases hr : r = rX n
        · subst r; simp only [a, RMState.setReg, RMState.setSlot, Function.update_self]
        · by_cases hr' : r = rC n
          · subst r; simp only [a, RMState.setReg, RMState.setSlot, Function.update_of_ne hCX,
              Function.update_self]
          · simp only [a, RMState.setReg, RMState.setSlot, Function.update_of_ne hr,
              Function.update_of_ne hr']
      · rfl
    have haslot : a.slot j = s.slot j := rfl
    simpa only [ka, haslot, heq, m, u, b] using h
  have hux : u.reg (rX n) = m := Function.update_self _ _ _
  have hm : m ≤ W := (min_le_left _ _).trans (hinv.1 _)
  have hcopy : RMExec B W M (assign (registerEnv n) (rC n) (.reg (rX n))) u v := by
    have h := assign_run (B := B) (M := M) (S := n) (registerEnv n) (rC n) (.reg (rX n)) u.reg
      (regsOk_reg _ hX) (by change u.reg (rX n) ≤ W; rwa [hux])
      (clean_updP (clean_updP hc hC 0) hX m) (by change 1 ≤ 12; omega) hC.1
    simpa only [v, Ex.eval, hux, RMState.setReg] using h.exec u.slot
  have hvC : v.reg (rC n) = m := Function.update_self _ _ _
  have hvSlot : v.slot j = markerPosition right (s.slot j) m := Function.update_self _ _ _
  have hdist : m ≤ markerDistance (B * M) right (s.slot j) := min_le_right _ _
  have hslotcap : v.slot j ≤ B * M := by
    rw [hvSlot]
    have hx := hinv.2 j
    cases right <;> simp [markerPosition, markerDistance] at hdist ⊢ <;> omega
  have hback : RMExec B W M (markerTravel j (!right)) v b := by
    have hbackCap : v.reg (rC n) ≤ markerDistance (B * M) (!right) (v.slot j) := by
      rw [hvC, hvSlot]
      have hx := hinv.2 j
      cases right with
      | false =>
        change m ≤ B * M - (s.slot j - m)
        change m ≤ s.slot j at hdist
        omega
      | true =>
        change m ≤ s.slot j + m
        omega
    have h := markerTravel_run (B := B) (W := W) (M := M) j (!right) v hslotcap hbackCap
    have hpos : markerPosition (!right) (v.slot j) (v.reg (rC n)) = s.slot j := by
      rw [hvC, hvSlot]
      cases right with
      | false =>
        change s.slot j - m + m = s.slot j
        change m ≤ s.slot j at hdist
        omega
      | true =>
        change s.slot j + m - m = s.slot j
        omega
    have heq : (v.setReg (rC n) 0).setSlot j (s.slot j) = b := by
      apply RMState.ext'
      · have hbc : b.reg (rC n) = 0 :=
          (Function.update_of_ne hCX _ _).trans (Function.update_self _ _ _)
        change upd (upd b.reg (rC n) m) (rC n) 0 = b.reg
        rw [Function.update_idem, upd_zero_of _ _ hbc]
      · change upd (upd s.slot j (markerPosition right (s.slot j) m)) j (s.slot j) = s.slot
        rw [Function.update_idem, Function.update_eq_self]
    rw [hpos, heq] at h
    exact h
  exact RMExec.seq hclear (RMExec.seq hloop (RMExec.seq hcopy hback))


end Agafonov.Holzer.Alg
