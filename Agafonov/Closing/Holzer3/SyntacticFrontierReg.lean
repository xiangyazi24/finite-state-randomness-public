module
public import Agafonov.Closing.Holzer3.SyntacticFrontier
@[expose] public section

/-!
# Logspace indexing of syntactic frontiers

Holzer (2002), Theorem 8. A polynomial-size packed frontier update
is register computable. When syntactic runs agree on positions,
its coordinates supply an indexed live schedule.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer

noncomputable section
open scoped BigOperators
variable {r k q : ℕ}

private theorem regComp_syntacticSymbol {gn gp : (Fin r → ℕ) → ℕ}
    (hn : RegComp r gn) (hp : RegComp r gp) (c : ℕ) :
    RegComp r (fun a => syntacticSymbol (gn a) (gp a) c) := by
  have hz := RegComp.indEq hp (RegComp.const r 0)
  have hr := RegComp.indEq hp (RegComp.add hn (RegComp.const r 1))
  by_cases h0 : c = 0
  · exact RegComp.of_eq (fun a => by simp [syntacticSymbol,h0]) hz
  · by_cases h3 : c = 3
    · exact RegComp.of_eq (fun a => by simp [syntacticSymbol,h3]) hr
    · exact RegComp.of_eq (fun a => by simp [syntacticSymbol,h0,h3])
        (RegComp.mul (RegComp.sub (RegComp.const r 1) hz)
          (RegComp.sub (RegComp.const r 1) hr))

private theorem regComp_frontierMaskBit {gx : (Fin r → ℕ) → ℕ} (hx : RegComp r gx)
    (q s : ℕ) : RegComp r (fun a => frontierMaskBit q (gx a) s) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.mod (RegComp.div (RegComp.mod hx (RegComp.const r (2^q)))
      (RegComp.const r (2^s))) (RegComp.const r 2))

private theorem regComp_frontierTagValue (M : HolzerMachine Bool k q)
    {gn gx : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hx : RegComp r gx)
    (u : Fin (q*4^k)) : RegComp r (fun a => frontierTagValue M (gn a) (gx a) u) := by
  classical
  have hb : RegComp r (fun a => frontierMaskBit q (gx a) (u.val%q)) :=
    regComp_frontierMaskBit hx q _
  have hs : RegComp r (fun a => ∑ j : Fin k, (1 - syntacticSymbol (gn a)
      (curN (2^q) (gn a) (gx a) j.val) (symCode (viewOfCode q u.val j)))) :=
    RegComp.finsum (fun j => RegComp.sub (RegComp.const r 1)
      (regComp_syntacticSymbol hn (regComp_curN hn hx j.val) _))
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.mul (RegComp.mul hb (RegComp.indEq hs (RegComp.const r 0)))
      (RegComp.const r (if ∃ a, actN M (u.val%q) (viewOfCode q u.val) = some a then 1 else 0)))

private theorem regComp_frontierSeen {m : ℕ}
    {f : (Fin r → ℕ) → Fin m → ℕ}
    (hf : ∀ i, RegComp r (fun a => f a i)) :
    RegComp r (fun a => frontierSeen (f a)) :=
  RegComp.of_eq (fun _ => rfl) (RegComp.indLt (RegComp.const r 0) (RegComp.finsum hf))

private theorem regComp_frontierNextBit (M : HolzerMachine Bool k q)
    {gn gx : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hx : RegComp r gx) (s : Fin q) :
    RegComp r (fun a => frontierNextBit M (gn a) (gx a) s) :=
  regComp_frontierSeen (fun u : Fin (q*4^k) =>
    RegComp.mul (regComp_frontierTagValue M hn hx u)
      (RegComp.const r (if tabS M u.val = s.val then 1 else 0)))

private theorem regComp_frontierDirFlag (M : HolzerMachine Bool k q)
    {gn gx : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hx : RegComp r gx)
    (j : Fin k) (d : ℕ) :
    RegComp r (fun a => frontierDirFlag M (gn a) (gx a) j d) :=
  regComp_frontierSeen (fun u : Fin (q*4^k) =>
    RegComp.mul (regComp_frontierTagValue M hn hx u)
      (RegComp.const r (if tabD M j u.val = d then 1 else 0)))

private theorem regComp_frontierDirection (M : HolzerMachine Bool k q)
    {gn gx : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hx : RegComp r gx) (j : Fin k) :
    RegComp r (fun a => frontierDirection M (gn a) (gx a) j) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.mul
      (RegComp.sub (RegComp.const r 1) (regComp_frontierDirFlag M hn hx j 0))
      (RegComp.add (RegComp.const r 1) (regComp_frontierDirFlag M hn hx j 2)))

private theorem regComp_frontierStep (M : HolzerMachine Bool k q)
    {gn gx : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) (hx : RegComp r gx) :
    RegComp r (fun a => frontierStepCode M (gn a) (gx a)) := by
  have hR : RegComp r (fun a => gn a+2) := RegComp.add hn (RegComp.const r 2)
  have hmask : RegComp r (fun a => packDigits 2 (frontierNextBit M (gn a) (gx a))) :=
    RegComp.of_eq (fun _ => rfl) (RegComp.finsum (fun s : Fin q =>
      RegComp.mul (RegComp.const r (2^s.val)) (regComp_frontierNextBit M hn hx s)))
  have hpos : RegComp r (fun a => ∑ j : Fin k, (gn a+2)^j.val *
      ((curN (2^q) (gn a) (gx a) j.val + frontierDirection M (gn a) (gx a) j - 1) %
        (gn a+2))) :=
    RegComp.finsum (fun j => RegComp.mul (RegComp.powc hR j.val)
      (RegComp.mod (RegComp.sub
        (RegComp.add (regComp_curN hn hx j.val) (regComp_frontierDirection M hn hx j))
        (RegComp.const r 1)) hR))
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.add hmask (RegComp.mul (RegComp.const r (2^q)) hpos))

private theorem regComp_frontierStart (M : HolzerMachine Bool k q)
    {gn : (Fin r → ℕ) → ℕ} (hn : RegComp r gn) :
    RegComp r (fun a => frontierStartCode M (gn a)) := by
  have hR : RegComp r (fun a => gn a+2) := RegComp.add hn (RegComp.const r 2)
  exact RegComp.of_eq (fun _ => rfl) (RegComp.add
    (RegComp.const r (packDigits 2 (fun s : Fin q => if s = M.start then 1 else 0)))
    (RegComp.mul (RegComp.const r (2^q)) (RegComp.finsum (fun j : Fin k =>
      RegComp.mul (RegComp.powc hR j.val) (RegComp.const r 1)))))

private theorem frontierIter_bound (M : HolzerMachine Bool k q) (a : Fin 1 → ℕ) (t i : ℕ) :
    frontierIterCode M (a 0) i <
      rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (1+1) → ℕ)^(q+k+1) := by
  have hcode := frontierIterCode_lt M (a 0) i
  have hbase := rBase_ge a
  have hs := rBase_snoc a t
  have hl := lt_rBase a 0
  have hb : 3 ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (1+1) → ℕ) := by omega
  have hr : a 0+2 ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (1+1) → ℕ) := by omega
  generalize rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (1+1) → ℕ) = B at hb hr ⊢
  apply hcode.trans_le
  calc
    2^q * (a 0+2)^k ≤ B^q * B^k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hr _)
    _ = B^(q+k) := (pow_add _ _ _).symm
    _ ≤ B^(q+k+1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- The syntactic frontier is obtained by a register-computable
bounded iteration, independently of any position agreement hypothesis. -/
theorem regComp_frontierIter (M : HolzerMachine Bool k q) :
    RegComp 2 (fun a => frontierIterCode M (a 0) (a 1)) := by
  have hs0 : RegComp 2 (fun a => frontierStepCode M (a 0) (a 1)) :=
    regComp_frontierStep M (RegComp.coord 2 0) (RegComp.coord 2 1)
  have hs : RegComp (1+1) (fun y => (fun (a : Fin 1 → ℕ) (x : ℕ) =>
      frontierStepCode M (a 0) x) (Fin.init y) (y (Fin.last 1))) :=
    RegComp.of_eq (fun _ => rfl) hs0
  have h0 : RegComp 1 (fun a => frontierStartCode M (a 0)) :=
    regComp_frontierStart M (RegComp.coord 1 0)
  exact RegComp.iter (step := fun (a : Fin 1 → ℕ) (x : ℕ) => frontierStepCode M (a 0) x)
    (c0 := fun a => frontierStartCode M (a 0)) hs h0 (q+k+1) (by omega)
    (fun a t i _ => frontierIter_bound M a t i)

/-- Agreement on all syntactic prefixes suffices to place a deterministic
machine's language in L-uniform NC¹. -/
theorem syntacticAgreement_uniformNC (M : HolzerMachine Bool k q)
    (hdet : HolzerDeterministic M.instruction) (ha : SyntacticAgreement M) :
    HolzerUniformLanguage M ∈ HolzerUniformNCClass := by
  let p (j : Fin k) (n t : ℕ) := curN (2^q) n (frontierIterCode M n t) j.val
  apply liveSchedule_uniformNC M hdet p
  · intro w t c _ hr
    exact (frontierIter_invariant M ha w.length t).2 c
      (realRun_syntactic M hdet w t c hr)
  · intro j
    exact lindexed_of_regComp (regComp_curN (RegComp.coord 2 0) (regComp_frontierIter M) j.val)

end

end Agafonov.Closing.Holzer3
