module
public import Agafonov.Holzer.UniformRefPacked
public import Agafonov.Holzer.UniformMachineReg
@[expose] public section

/-!
# Register computability of the packed reference run

Holzer (2002), Theorem 8. The packed iterate of the reference run is a
register-computable function of the word length and the time.
-/

namespace Agafonov.Holzer

noncomputable section

variable {r k q : ℕ}

theorem regComp_curN {gn gx : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hx : RegComp r gx)
    (h : ℕ) : RegComp r (fun a => curN q (gn a) (gx a) h) := by
  have hR : RegComp r (fun a => gn a + 2) := RegComp.add hn (RegComp.const r 2)
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.mod (RegComp.div (RegComp.div hx (RegComp.const r q)) (RegComp.powc hR h)) hR)

theorem regComp_falseCode {gn gp : (Fin r → ℕ) → ℕ} (hn : RegComp r gn)
    (hp : RegComp r gp) : RegComp r (fun a => falseCode (gn a) (gp a)) := by
  have e0 : RegComp r (fun a => if gp a = 0 then 1 else 0) :=
    RegComp.indEq hp (RegComp.const r 0)
  have e1 : RegComp r (fun a => if gp a = gn a + 1 then 1 else 0) :=
    RegComp.indEq hp (RegComp.add hn (RegComp.const r 1))
  refine RegComp.of_eq (fun a => ?_)
    (RegComp.mul (RegComp.sub (RegComp.const r 1) e0) (RegComp.add (RegComp.const r 2) e1))
  unfold falseCode
  by_cases h0 : gp a = 0
  · simp [h0]
  · by_cases h1 : gp a = gn a + 1 <;> simp [h0, h1]

theorem regComp_uN {gn gx : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hx : RegComp r gx) :
    RegComp r (fun a => uN q k (gn a) (gx a)) := by
  have hs : RegComp r (fun a => ∑ h : Fin k,
      4 ^ h.val * falseCode (gn a) (curN q (gn a) (gx a) h.val)) :=
    RegComp.finsum (fun h => RegComp.mul (RegComp.const r _)
      (regComp_falseCode hn (regComp_curN hn hx h.val)))
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.add (RegComp.mod hx (RegComp.const r q)) (RegComp.mul (RegComp.const r q) hs))

theorem regComp_stepN (M : HolzerMachine Bool k q) {gn gx : (Fin r → ℕ) → ℕ}
    (hn : RegComp r gn) (hx : RegComp r gx) :
    RegComp r (fun a => stepN M (gn a) (gx a)) := by
  have hq : 0 < q := fin_pos' M.start
  have hu : RegComp r (fun a => uN q k (gn a) (gx a)) := regComp_uN hn hx
  have hR : RegComp r (fun a => gn a + 2) := RegComp.add hn (RegComp.const r 2)
  have hS : RegComp r (fun a => tabS M (uN q k (gn a) (gx a))) :=
    RegComp.table_of_lt hu (tabS M) (q * 4 ^ k) (fun _ => uN_lt hq _ _)
  have hD : ∀ h : Fin k, RegComp r (fun a => tabD M h (uN q k (gn a) (gx a))) :=
    fun h => RegComp.table_of_lt hu (tabD M h) (q * 4 ^ k) (fun _ => uN_lt hq _ _)
  have hpack : RegComp r (fun a => ∑ h : Fin k, (gn a + 2) ^ h.val *
      (curN q (gn a) (gx a) h.val + tabD M h (uN q k (gn a) (gx a)) - 1)) :=
    RegComp.finsum (fun h => RegComp.mul (RegComp.powc hR h.val)
      (RegComp.sub (RegComp.add (regComp_curN hn hx h.val) (hD h)) (RegComp.const r 1)))
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.add hS (RegComp.mul (RegComp.const r q) hpack))

theorem regComp_startN (M : HolzerMachine Bool k q) {gn : (Fin r → ℕ) → ℕ}
    (hn : RegComp r gn) : RegComp r (fun a => startN M (gn a)) := by
  have hR : RegComp r (fun a => gn a + 2) := RegComp.add hn (RegComp.const r 2)
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.add (RegComp.const r M.start.val) (RegComp.mul (RegComp.const r q)
      (RegComp.finsum (fun h : Fin k => RegComp.mul (RegComp.powc hR h.val)
        (RegComp.const r 1)))))

theorem iterN_bound (M : HolzerMachine Bool k q) (a : Fin 1 → ℕ) (t i : ℕ) :
    iterN M (a 0) i <
      rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (1 + 1) → ℕ) ^ (q + k + 1) := by
  have h1 := iterN_lt M (a 0) i
  have hB := rBase_ge a
  have hs := rBase_snoc a t
  have hl := lt_rBase a 0
  have hB' : 3 ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (1 + 1) → ℕ) := by omega
  have hR' : a 0 + 2 ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (1 + 1) → ℕ) := by omega
  generalize rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (1 + 1) → ℕ) = B' at hB' hR' ⊢
  have h2 : q * (a 0 + 2) ^ k ≤ q * B' ^ k :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR' _)
  have h3 : q < B' ^ q := lt_pow_of_ge3 hB' q
  have h4 : 0 < B' ^ k := pow_pos (by omega) k
  have h5 : q * B' ^ k < B' ^ q * B' ^ k := by nlinarith
  have h6 : B' ^ q * B' ^ k = B' ^ (q + k) := (pow_add _ _ _).symm
  have h7 : B' ^ (q + k) ≤ B' ^ (q + k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- The packed iterate of the reference run is register computable. -/
theorem regComp_iterN (M : HolzerMachine Bool k q) :
    RegComp 2 (fun y => iterN M (y 0) (y 1)) := by
  have hs0 : RegComp 2 (fun y => stepN M (y 0) (y 1)) :=
    regComp_stepN M (RegComp.coord 2 0) (RegComp.coord 2 1)
  have hs : RegComp (1 + 1) (fun y => (fun (a : Fin 1 → ℕ) (x : ℕ) => stepN M (a 0) x)
      (Fin.init y) (y (Fin.last 1))) :=
    RegComp.of_eq (fun _ => rfl) hs0
  have h0 : RegComp 1 (fun a => startN M (a 0)) := regComp_startN M (RegComp.coord 1 0)
  exact RegComp.iter (step := fun (a : Fin 1 → ℕ) (x : ℕ) => stepN M (a 0) x)
    (c0 := fun a => startN M (a 0)) hs h0 (q + k + 1) (by omega)
    (fun a t i _ => iterN_bound M a t i)

end

end Agafonov.Holzer
