module
public import Agafonov.Holzer.UniformMachineStep
@[expose] public section

/-!
# Register computability of the packed machine step

The arithmetic step of a deterministic head machine on the unary tuple is a
register-computable function; iterating it gives register computability of the
acceptance indicator (Holzer, Lemma 7).
-/

namespace Agafonov.Holzer

open scoped BigOperators

theorem RegComp.lift_init {r : ℕ} {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) :
    RegComp (r + 1) (fun y => f (Fin.init y)) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.comp hf (fun i => RegComp.coord (r + 1) i.castSucc))

theorem RegComp.table_of_lt {r : ℕ} {f : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (t : ℕ → ℕ)
    (n : ℕ) (hlt : ∀ a, f a < n) : RegComp r (fun a => t (f a)) :=
  RegComp.of_eq (fun a => by simp [hlt a]) (RegComp.table hf t n)

theorem regComp_tupleTerm {r : ℕ} (j : ℕ) : RegComp r (fun b => tupleTerm b j) := by
  by_cases h : j < r
  · exact RegComp.of_eq (fun b => by simp [tupleTerm, h])
      (RegComp.add (RegComp.coord r ⟨j, h⟩) (RegComp.const r 1))
  · exact RegComp.of_eq (fun b => by simp [tupleTerm, h]) (RegComp.const r 0)

theorem regComp_before {r : ℕ} : ∀ j : ℕ, RegComp r (fun b => uniformTupleBefore b j)
  | 0 => RegComp.of_eq (fun b => by simp [uniformTupleBefore]) (RegComp.const r 0)
  | j + 1 => RegComp.of_eq (fun b => (uniformTupleBefore_succ' b j).symm)
      (RegComp.add (regComp_before j) (regComp_tupleTerm j))

theorem regComp_radix {r : ℕ} : RegComp r (fun b => tapeRadix b) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.add (regComp_before r) (RegComp.const r 2))

theorem tapeV_lt {r : ℕ} (b : Fin r → ℕ) (p : ℕ) : tapeV b p < 4 := by
  unfold tapeV
  split_ifs <;> omega

theorem regComp_tapeV {r : ℕ} {g : (Fin (r + 1) → ℕ) → ℕ} (hg : RegComp (r + 1) g) :
    RegComp (r + 1) (fun y => tapeV (Fin.init y) (g y)) := by
  have hL : RegComp (r + 1) (fun y => uniformTupleBefore (Fin.init y) r) :=
    (regComp_before r).lift_init
  have e1 : RegComp (r + 1)
      (fun y => if g y = uniformTupleBefore (Fin.init y) r + 1 then 1 else 0) :=
    RegComp.indEq hg (RegComp.add hL (RegComp.const _ 1))
  have e0 : RegComp (r + 1) (fun y => if g y = 0 then 1 else 0) :=
    RegComp.indEq hg (RegComp.const _ 0)
  have s : RegComp (r + 1) (fun y => ∑ i : Fin r,
      (if g y = uniformTupleBefore (Fin.init y) (i.val + 1) then 1 else 0)) :=
    RegComp.finsum (fun i => RegComp.indEq hg (regComp_before (i.val + 1)).lift_init)
  have e2 : RegComp (r + 1) (fun y => if 0 < ∑ i : Fin r,
      (if g y = uniformTupleBefore (Fin.init y) (i.val + 1) then 1 else 0) then 1 else 0) :=
    RegComp.indLt (RegComp.const _ 0) s
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.add (RegComp.mul (RegComp.const _ 3) e1)
      (RegComp.mul (RegComp.sub (RegComp.sub (RegComp.const _ 1) e0) e1)
        (RegComp.add (RegComp.const _ 1) e2)))

theorem regComp_curPos {r k q : ℕ} {gx : (Fin (r + 1) → ℕ) → ℕ} (hx : RegComp (r + 1) gx)
    (h : Fin k) : RegComp (r + 1) (fun y => curPos q (Fin.init y) (gx y) h) := by
  have hR : RegComp (r + 1) (fun y => tapeRadix (Fin.init y)) :=
    (regComp_radix (r := r)).lift_init
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.mod (RegComp.div (RegComp.div hx (RegComp.const _ q))
      (RegComp.powc hR h.val)) hR)

theorem regComp_uOf {r k q : ℕ} {gx : (Fin (r + 1) → ℕ) → ℕ} (hx : RegComp (r + 1) gx) :
    RegComp (r + 1) (fun y => uOf q k (Fin.init y) (gx y)) := by
  have hv : ∀ h : Fin k, RegComp (r + 1)
      (fun y => tapeV (Fin.init y) (curPos q (Fin.init y) (gx y) h)) :=
    fun h => regComp_tapeV (regComp_curPos hx h)
  have hs : RegComp (r + 1) (fun y => ∑ h : Fin k,
      4 ^ h.val * tapeV (Fin.init y) (curPos q (Fin.init y) (gx y) h)) :=
    RegComp.finsum (fun h => RegComp.mul (RegComp.const _ _) (hv h))
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.add (RegComp.mod hx (RegComp.const _ q)) (RegComp.mul (RegComp.const _ q) hs))

theorem uOf_lt {r k q : ℕ} (hq : 0 < q) (b : Fin r → ℕ) (x : ℕ) :
    uOf q k b x < q * 4 ^ k := by
  unfold uOf
  exact state_pack_lt _ _ _ (Nat.mod_lt _ hq) (packDigits_lt _ (fun h => tapeV_lt _ _))

theorem regComp_stepFun {r k q : ℕ} (H : HolzerMachine Bool k q) :
    RegComp (r + 1) (fun y => stepFun H (Fin.init y) (y (Fin.last r))) := by
  have hq : 0 < q := fin_pos' H.start
  have hx : RegComp (r + 1) (fun y => y (Fin.last r)) := RegComp.coord _ _
  have hR : RegComp (r + 1) (fun y => tapeRadix (Fin.init y)) :=
    (regComp_radix (r := r)).lift_init
  have hu : RegComp (r + 1) (fun y => uOf q k (Fin.init y) (y (Fin.last r))) :=
    regComp_uOf hx
  have hS : RegComp (r + 1) (fun y => tabS H (uOf q k (Fin.init y) (y (Fin.last r)))) :=
    RegComp.table_of_lt hu (tabS H) (q * 4 ^ k) (fun y => uOf_lt hq _ _)
  have hD : ∀ h : Fin k, RegComp (r + 1)
      (fun y => tabD H h (uOf q k (Fin.init y) (y (Fin.last r)))) :=
    fun h => RegComp.table_of_lt hu (tabD H h) (q * 4 ^ k) (fun y => uOf_lt hq _ _)
  have hp : ∀ h : Fin k, RegComp (r + 1)
      (fun y => curPos q (Fin.init y) (y (Fin.last r)) h) :=
    fun h => regComp_curPos hx h
  have hpack : RegComp (r + 1) (fun y => ∑ h : Fin k, tapeRadix (Fin.init y) ^ h.val *
      (curPos q (Fin.init y) (y (Fin.last r)) h +
        tabD H h (uOf q k (Fin.init y) (y (Fin.last r))) - 1)) :=
    RegComp.finsum (fun h => RegComp.mul (RegComp.powc hR h.val)
      (RegComp.sub (RegComp.add (hp h) (hD h)) (RegComp.const _ 1)))
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.add hS (RegComp.mul (RegComp.const _ q) hpack))

theorem regComp_startCode {r k q : ℕ} (H : HolzerMachine Bool k q) :
    RegComp r (startCode H) := by
  have hR : RegComp r (fun b => tapeRadix b) := regComp_radix
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.add (RegComp.const r H.start.val)
      (RegComp.mul (RegComp.const r q)
        (RegComp.finsum (fun h : Fin k =>
          RegComp.mul (RegComp.powc hR h.val) (RegComp.const r 1)))))

theorem regComp_accFun {r k q : ℕ} (H : HolzerMachine Bool k q) :
    RegComp (r + 1) (fun y => accFun H (Fin.init y) (y (Fin.last r))) := by
  have hq : 0 < q := fin_pos' H.start
  have hI : RegComp (r + 1)
      (fun y => (stepFun H (Fin.init y))^[y (Fin.last r)] (startCode H (Fin.init y))) :=
    RegComp.iter (step := stepFun H) (c0 := startCode H) (regComp_stepFun H)
      (regComp_startCode H) (q + k + 1) (by omega) (fun a t i _ => stepIter_lt H a t i)
  have hu : RegComp (r + 1) (fun y => uOf q k (Fin.init y)
      ((stepFun H (Fin.init y))^[y (Fin.last r)] (startCode H (Fin.init y)))) :=
    regComp_uOf hI
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.table_of_lt hu (tabF H) (q * 4 ^ k) (fun y => uOf_lt hq _ _))

open scoped Classical in
/-- The acceptance indicator of a deterministic head machine on unary tuples is
register computable. -/
theorem regComp_accept {r k q : ℕ} (H : HolzerMachine Bool k q)
    (hdet : HolzerDeterministic H.instruction) :
    RegComp r (fun b => if HolzerUniformAccepts H (holzerTuple b) then 1 else 0) := by
  have hN : RegComp r (fun b => q * tapeRadix b ^ k) :=
    RegComp.mul (RegComp.const r q) (RegComp.powc regComp_radix k)
  have hg : ∀ i : Fin (r + 1), RegComp r
      (fun b => (Fin.snoc (α := fun _ => ℕ) b (q * tapeRadix b ^ k) : Fin (r + 1) → ℕ) i) := by
    intro i
    induction i using Fin.lastCases with
    | last => exact RegComp.of_eq (fun b => by simp) hN
    | cast j => exact RegComp.of_eq (fun b => by simp) (RegComp.coord r j)
  have hc := RegComp.comp (regComp_accFun (r := r) H) hg
  refine RegComp.of_eq (fun b => ?_) hc
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact accFun_eq H b hdet _ (le_of_eq (by rw [tapeRadix_eq]))

end Agafonov.Holzer
