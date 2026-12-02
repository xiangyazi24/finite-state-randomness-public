import Agafonov.Holzer.UniformDescentRegStep
import Agafonov.Holzer.UniformPack

namespace Agafonov.Holzer

noncomputable section

attribute [local irreducible] uniformPermCode

open scoped BigOperators

/-- The mixed radix used for the seven numerical fields of a descent state. -/
def descentRadix (Bd P : ℕ → ℕ) (a : Fin 2 → ℕ) : ℕ :=
  5 ^ 5 + 2 * Bd (a 0) + P (a 0) + a 1 + 8

/-- Mixed-radix representation of a coded descent state. -/
def dcPack (R : ℕ) (c : DCode) : ℕ :=
  packDigits R (dcDigit c)

/-- Decode the seven successive radix digits into a coded descent state. -/
def dcUnpack (R X : ℕ) : DCode :=
  ⟨X / R ^ 0 % R, X / R ^ 1 % R, X / R ^ 2 % R,
    X / R ^ 3 % R, X / R ^ 4 % R, X / R ^ 5 % R,
    X / R ^ 6 % R⟩

/-- The packed transition with the two external parameters left in the input.
Its register-computability is the remaining transition lemma. -/
def dcPackedStep (labN : ℕ → ℕ → ℕ) (Bd P : ℕ → ℕ)
    (y : Fin 3 → ℕ) : ℕ :=
  let a := Fin.init y
  let R := descentRadix Bd P a
  dcPack R (dcStep (labN (a 0)) (dcUnpack R (y (Fin.last 2))))

/-- The packed output map, including selection of one descriptor component. -/
def dcPackedOut (labN : ℕ → ℕ → ℕ) (Bd P : ℕ → ℕ)
    (i : ℕ) (y : Fin 3 → ℕ) : ℕ :=
  let a := Fin.init y
  dcComp i (dcOut (labN (a 0))
    (dcUnpack (descentRadix Bd P a) (y (Fin.last 2))))

private theorem regComp_onFirst {f : (Fin 1 → ℕ) → ℕ}
    (hf : RegComp 1 f) :
    RegComp 2 (fun a => f (fun _ : Fin 1 => a 0)) :=
  RegComp.comp hf (fun _ => RegComp.coord 2 0)

/-- Packing a fixed number of register-computable digits is register-computable
(Holzer, 2002, Theorem 8). -/
theorem regComp_packDigits {r : ℕ} {R : (Fin r → ℕ) → ℕ}
    {d : Fin 7 → (Fin r → ℕ) → ℕ}
    (hR : RegComp r R) (hd : ∀ i, RegComp r (d i)) :
    RegComp r (fun a => packDigits (R a) (fun i => d i a)) := by
  have hs : RegComp r (fun a => ∑ i : Fin 7, R a ^ i.val * d i a) :=
    RegComp.finsum (fun i => RegComp.mul (RegComp.powc hR i.val) (hd i))
  exact RegComp.of_eq (fun _ => rfl) hs

/-- The radix is register-computable from the two external parameters
(Holzer, 2002, Theorem 8). -/
theorem regComp_descentRadix (Bd P : ℕ → ℕ)
    (hBd : RegComp 1 (fun a => Bd (a 0)))
    (hP : RegComp 1 (fun a => P (a 0))) :
    RegComp 2 (descentRadix Bd P) := by
  have hBd' : RegComp 2 (fun a => Bd (a 0)) := regComp_onFirst hBd
  have hP' : RegComp 2 (fun a => P (a 0)) := regComp_onFirst hP
  unfold descentRadix
  exact RegComp.add
    (RegComp.add
      (RegComp.add
        (RegComp.add (RegComp.const 2 (5 ^ 5))
          (RegComp.mul (RegComp.const 2 2) hBd'))
        hP')
      (RegComp.coord 2 (Fin.last 1)))
    (RegComp.const 2 8)

/-- The initial packed state is register-computable
(Holzer, 2002, Theorem 8). -/
theorem regComp_dcInitPack (Bd P : ℕ → ℕ)
    (hBd : RegComp 1 (fun a => Bd (a 0)))
    (hP : RegComp 1 (fun a => P (a 0))) :
    RegComp 2 (fun a =>
      dcPack (descentRadix Bd P a) (dcInit (P (a 0)) (a 1))) := by
  have hR := regComp_descentRadix Bd P hBd hP
  have hP' : RegComp 2 (fun a => P (a 0)) := regComp_onFirst hP
  have hd : ∀ i : Fin 7,
      RegComp 2 (fun a => dcDigit (dcInit (P (a 0)) (a 1)) i) := by
    intro i
    fin_cases i
    · simpa [dcDigit, dcInit] using (RegComp.const 2 1)
    · simpa [dcDigit, dcInit] using (RegComp.const 2 (uniformPermCode 1))
    · simpa [dcDigit, dcInit] using (RegComp.const 2 0)
    · simpa [dcDigit, dcInit] using (RegComp.coord 2 (Fin.last 1))
    · simpa [dcDigit, dcInit] using hP'
    · simpa [dcDigit, dcInit] using (RegComp.const 2 0)
    · simpa [dcDigit, dcInit] using (RegComp.const 2 0)
  exact regComp_packDigits hR hd

/-- Every digit of a valid packed state is recovered by division and remainder. -/
theorem dcPack_digit {R : ℕ} {c : DCode}
    (hR : 0 < R) (hd : ∀ i, dcDigit c i < R) (i : Fin 7) :
    dcPack R c / R ^ i.val % R = dcDigit c i :=
  packDigits_digit hR (dcDigit c) hd i

/-- Unpacking a state whose digits fit the radix recovers the original state. -/
theorem dcUnpack_dcPack {R : ℕ} {c : DCode}
    (hR : 0 < R) (hd : ∀ i, dcDigit c i < R) :
    dcUnpack R (dcPack R c) = c := by
  have key : ∀ i : Fin 7, dcPack R c / R ^ i.val % R = dcDigit c i :=
    dcPack_digit hR hd
  have h0 : dcPack R c / R ^ 0 % R = c.p := by
    exact key 0
  have h1 : dcPack R c / R ^ 1 % R = c.ac := by
    exact key 1
  have h2 : dcPack R c / R ^ 2 % R = c.e := by
    exact key 2
  have h3 : dcPack R c / R ^ 3 % R = c.j := by
    exact key 3
  have h4 : dcPack R c / R ^ 4 % R = c.big := by
    exact key 4
  have h5 : dcPack R c / R ^ 5 % R = c.s := by
    exact key 5
  have h6 : dcPack R c / R ^ 6 % R = c.k := by
    exact key 6
  calc dcUnpack R (dcPack R c)
      = ⟨c.p, c.ac, c.e, c.j, c.big, c.s, c.k⟩ := by
        unfold dcUnpack
        rw [h0, h1, h2, h3, h4, h5, h6]
    _ = c := rfl

theorem dcDigit_lt {c : DCode} {R : ℕ} (h0 : c.p < R) (h1 : c.ac < R)
    (h2 : c.e < R) (h3 : c.j < R) (h4 : c.big < R) (h5 : c.s < R)
    (h6 : c.k < R) (i : Fin 7) : dcDigit c i < R := by
  unfold dcDigit
  split_ifs <;> assumption

/-- The bounds of the descent invariant, as a hypothesis on a label family. -/
def DescInv (labN : ℕ → ℕ → ℕ) (Bd P : ℕ → ℕ) : Prop :=
  ∀ n j t,
    (dcRun (labN n) t (dcInit (P n) j)).p ≤ 2 * Bd n + 1 ∧
    (dcRun (labN n) t (dcInit (P n) j)).ac < 5 ^ 5 ∧
    (dcRun (labN n) t (dcInit (P n) j)).e ≤ 1 ∧
    (dcRun (labN n) t (dcInit (P n) j)).s ≤ 1 ∧
    (dcRun (labN n) t (dcInit (P n) j)).k ≤ 1 ∧
    (dcRun (labN n) t (dcInit (P n) j)).j ≤ j ∧
    (dcRun (labN n) t (dcInit (P n) j)).big ≤ P n

theorem dcRun_digit_lt {labN : ℕ → ℕ → ℕ} {Bd P : ℕ → ℕ}
    (hinv : DescInv labN Bd P) (a : Fin 2 → ℕ) (t : ℕ) (i : Fin 7) :
    dcDigit (dcRun (labN (a 0)) t (dcInit (P (a 0)) (a 1))) i <
      descentRadix Bd P a := by
  obtain ⟨hp, hac, he, hs, hk, hj, hbig⟩ := hinv (a 0) (a 1) t
  unfold descentRadix
  exact dcDigit_lt (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) i

/-- The invariant bounds all seven digits by the chosen mixed radix, so every
coded descent state has a packed representation below the seventh radix power. -/
theorem dcRun_pack_lt {labN : ℕ → ℕ → ℕ} {Bd P : ℕ → ℕ}
    (hinv : DescInv labN Bd P) (a : Fin 2 → ℕ) (t : ℕ) :
    dcPack (descentRadix Bd P a)
      (dcRun (labN (a 0)) t (dcInit (P (a 0)) (a 1))) <
      descentRadix Bd P a ^ 7 :=
  packDigits_lt _ (dcRun_digit_lt hinv a t)

private theorem dcPackedStep_snoc (labN : ℕ → ℕ → ℕ) (Bd P : ℕ → ℕ)
    (a : Fin 2 → ℕ) (x : ℕ) :
    dcPackedStep labN Bd P (Fin.snoc (α := fun _ => ℕ) a x) =
      dcPack (descentRadix Bd P a)
        (dcStep (labN (a 0))
          (dcUnpack (descentRadix Bd P a) x)) := by
  simp only [dcPackedStep, Fin.init_snoc, Fin.snoc_last]

private theorem dcPackedRun_eq_aux (labN : ℕ → ℕ → ℕ) (Bd P : ℕ → ℕ)
    (a : Fin 2 → ℕ) :
    ∀ t (c : DCode),
      (∀ u i, dcDigit (dcRun (labN (a 0)) u c) i <
        descentRadix Bd P a) →
      (fun x => dcPackedStep labN Bd P (Fin.snoc (α := fun _ => ℕ) a x))^[t]
        (dcPack (descentRadix Bd P a) c) =
        dcPack (descentRadix Bd P a)
          (dcRun (labN (a 0)) t c) := by
  intro t
  induction t with
  | zero =>
      intro c _hbound
      rfl
  | succ t ih =>
      intro c hbound
      rw [Function.iterate_succ_apply]
      have hR : 0 < descentRadix Bd P a := by
        unfold descentRadix
        omega
      have hstep :
          dcPackedStep labN Bd P
            (Fin.snoc (α := fun _ => ℕ) a (dcPack (descentRadix Bd P a) c)) =
          dcPack (descentRadix Bd P a)
            (dcStep (labN (a 0)) c) := by
        rw [dcPackedStep_snoc, dcUnpack_dcPack (c := c) hR (hbound 0)]
      rw [hstep]
      exact ih (dcStep (labN (a 0)) c) (fun u i => hbound (u + 1) i)

/-- Repeated packed transitions agree with the coded descent run. -/
theorem dcPackedRun_eq {labN : ℕ → ℕ → ℕ} {Bd P : ℕ → ℕ}
    (hinv : DescInv labN Bd P) (a : Fin 2 → ℕ) (t : ℕ) :
    (fun x => dcPackedStep labN Bd P (Fin.snoc (α := fun _ => ℕ) a x))^[t]
        (dcPack (descentRadix Bd P a) (dcInit (P (a 0)) (a 1))) =
      dcPack (descentRadix Bd P a)
        (dcRun (labN (a 0)) t (dcInit (P (a 0)) (a 1))) :=
  dcPackedRun_eq_aux labN Bd P a t (dcInit (P (a 0)) (a 1))
    (fun u i => dcRun_digit_lt hinv a u i)

/-- The packed run satisfies the all-iterates polynomial capacity premise
required by register-program iteration (Holzer, 2002, Theorem 8). -/
theorem dcRun_pack_iterBound {labN : ℕ → ℕ → ℕ} {Bd P : ℕ → ℕ}
    (hBd : RegComp 1 (fun a => Bd (a 0)))
    (hP : RegComp 1 (fun a => P (a 0)))
    (hinv : DescInv labN Bd P) :
    ∃ E, 1 ≤ E ∧ ∀ (a : Fin 2 → ℕ) (t i : ℕ), i ≤ t →
      dcPack (descentRadix Bd P a)
        (dcRun (labN (a 0)) i (dcInit (P (a 0)) (a 1))) <
      rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 3 → ℕ) ^ E := by
  obtain ⟨Q⟩ := regComp_descentRadix Bd P hBd hP
  refine ⟨7 * (Q.d + 1), by omega, ?_⟩
  intro a t i _hi
  have hrad : descentRadix Bd P a < rBase a ^ (Q.d + 1) :=
    Q.value_lt a
  have hpack := dcRun_pack_lt hinv a i
  have hbase : rBase a ≤
      rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 3 → ℕ) := by
    rw [rBase_snoc]
    omega
  calc
    dcPack (descentRadix Bd P a)
        (dcRun (labN (a 0)) i (dcInit (P (a 0)) (a 1))) <
        descentRadix Bd P a ^ 7 := hpack
    _ < (rBase a ^ (Q.d + 1)) ^ 7 :=
      Nat.pow_lt_pow_left hrad (by decide)
    _ = rBase a ^ (7 * (Q.d + 1)) := by
      rw [← pow_mul, Nat.mul_comm (Q.d + 1) 7]
    _ ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 3 → ℕ) ^
        (7 * (Q.d + 1)) :=
      Nat.pow_le_pow_left hbase _

/-- Each radix digit of a register-computable number is register-computable. -/
theorem regComp_radixDigit {r : ℕ} {R X : (Fin r → ℕ) → ℕ}
    (hR : RegComp r R) (hX : RegComp r X) (i : ℕ) :
    RegComp r (fun y => X y / R y ^ i % R y) :=
  RegComp.mod (RegComp.div hX (RegComp.powc hR i)) hR

theorem DCReg.unpack {r : ℕ} {R X : (Fin r → ℕ) → ℕ}
    (hR : RegComp r R) (hX : RegComp r X) :
    DCReg (fun y => dcUnpack (R y) (X y)) :=
  DCReg.mk (regComp_radixDigit hR hX 0) (regComp_radixDigit hR hX 1)
    (regComp_radixDigit hR hX 2) (regComp_radixDigit hR hX 3)
    (regComp_radixDigit hR hX 4) (regComp_radixDigit hR hX 5)
    (regComp_radixDigit hR hX 6)

theorem regComp_dcRadix (Bd P : ℕ → ℕ)
    (hBd : RegComp 1 (fun a => Bd (a 0)))
    (hP : RegComp 1 (fun a => P (a 0))) :
    RegComp 3 (fun y => descentRadix Bd P (Fin.init y)) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.comp (regComp_descentRadix Bd P hBd hP)
      (fun i => RegComp.coord 3 i.castSucc))

/-- The packed transition is register-computable once the label of the current
node is (Holzer, 2002, Theorem 8). -/
theorem regComp_dcPackedStep (labN : ℕ → ℕ → ℕ) (Bd P : ℕ → ℕ)
    (hBd : RegComp 1 (fun a => Bd (a 0)))
    (hP : RegComp 1 (fun a => P (a 0)))
    (hl : RegComp 3 (fun y =>
      labN (Fin.init y 0)
        (dcUnpack (descentRadix Bd P (Fin.init y)) (y (Fin.last 2))).p)) :
    RegComp 3 (dcPackedStep labN Bd P) := by
  have hR := regComp_dcRadix Bd P hBd hP
  have hX : RegComp 3 (fun y => y (Fin.last 2)) := RegComp.coord 3 (Fin.last 2)
  have hc := DCReg.unpack hR hX
  have hs := DCReg.step (lab := fun y p => labN (Fin.init y 0) p) hc hl
  exact RegComp.of_eq (fun y => rfl) (regComp_packDigits hR hs)

/-- The packed output component is register-computable once the label of the
current node is (Holzer, 2002, Theorem 8). -/
theorem regComp_dcPackedOut (labN : ℕ → ℕ → ℕ) (Bd P : ℕ → ℕ)
    (hBd : RegComp 1 (fun a => Bd (a 0)))
    (hP : RegComp 1 (fun a => P (a 0)))
    (hl : RegComp 3 (fun y =>
      labN (Fin.init y 0)
        (dcUnpack (descentRadix Bd P (Fin.init y)) (y (Fin.last 2))).p))
    (i : ℕ) :
    RegComp 3 (dcPackedOut labN Bd P i) := by
  have hR := regComp_dcRadix Bd P hBd hP
  have hX : RegComp 3 (fun y => y (Fin.last 2)) := RegComp.coord 3 (Fin.last 2)
  have hc := DCReg.unpack hR hX
  exact RegComp.of_eq (fun y => rfl)
    (DCReg.out (lab := fun y p => labN (Fin.init y 0) p) hc hl i)

private theorem regComp_snocArgs {s : ℕ} {f : (Fin s → ℕ) → ℕ} (hf : RegComp s f) :
    ∀ q : Fin (s + 1), RegComp s (fun a => (Fin.snoc (α := fun _ => ℕ) a (f a) : Fin (s + 1) → ℕ) q) := by
  intro q
  induction q using Fin.lastCases with
  | last => exact RegComp.of_eq (fun _ => by simp [Fin.snoc_last]) hf
  | cast j => exact RegComp.of_eq (fun _ => by simp) (RegComp.coord s j)

/-- If the packed transition and packed output are register-computable, then
the complete coded descent output is register-computable
(Holzer, 2002, Theorem 8). -/
theorem regComp_dcRunOut_of_packed {labN : ℕ → ℕ → ℕ} {H P Bd : ℕ → ℕ}
    (hH : RegComp 1 (fun a => H (a 0)))
    (hP : RegComp 1 (fun a => P (a 0)))
    (hBd : RegComp 1 (fun a => Bd (a 0)))
    (hinv : DescInv labN Bd P) (i : ℕ)
    (hstep : RegComp 3 (dcPackedStep labN Bd P))
    (hout : RegComp 3 (dcPackedOut labN Bd P i)) :
    RegComp 2 (fun a => dcComp i (dcOut (labN (a 0))
      (dcRun (labN (a 0)) (H (a 0)) (dcInit (P (a 0)) (a 1))))) := by
  let step : (Fin 2 → ℕ) → ℕ → ℕ :=
    fun a x => dcPackedStep labN Bd P (Fin.snoc a x)
  let c0 : (Fin 2 → ℕ) → ℕ :=
    fun a => dcPack (descentRadix Bd P a) (dcInit (P (a 0)) (a 1))
  have hs : RegComp 3 (fun y => step (Fin.init y) (y (Fin.last 2))) :=
    RegComp.of_eq (fun y => by
      change dcPackedStep labN Bd P y =
        dcPackedStep labN Bd P (Fin.snoc (Fin.init y) (y (Fin.last 2)))
      rw [Fin.snoc_init_self]) hstep
  have hinit : RegComp 2 c0 := regComp_dcInitPack Bd P hBd hP
  obtain ⟨E, hE, hbound⟩ := dcRun_pack_iterBound hBd hP hinv
  have hbd : ∀ (a : Fin 2 → ℕ) (t z : ℕ), z ≤ t →
      (step a)^[z] (c0 a) < rBase (Fin.snoc a t : Fin 3 → ℕ) ^ E := by
    intro a t z hz
    change (fun x => dcPackedStep labN Bd P (Fin.snoc a x))^[z]
      (dcPack (descentRadix Bd P a) (dcInit (P (a 0)) (a 1))) <
      rBase (Fin.snoc a t : Fin 3 → ℕ) ^ E
    rw [dcPackedRun_eq hinv a z]
    exact hbound a t z hz
  have hiter : RegComp 3 (fun y =>
      (step (Fin.init y))^[y (Fin.last 2)] (c0 (Fin.init y))) :=
    RegComp.iter hs hinit E hE hbd
  have hH2 : RegComp 2 (fun a => H (a 0)) :=
    RegComp.comp hH (fun _ => RegComp.coord 2 0)
  have hiter2 : RegComp 2 (fun a => (step a)^[H (a 0)] (c0 a)) :=
    RegComp.of_eq (fun a => by
        have h2 : (Fin.snoc (α := fun _ => ℕ) a (H (a 0)) : Fin 3 → ℕ)
            (Fin.last 2) = H (a 0) := Fin.snoc_last _ _
        simp only [Fin.init_snoc]
        exact congrArg (fun k => (step a)^[k] (c0 a)) h2)
      (RegComp.comp hiter (regComp_snocArgs hH2))
  have hfinal : RegComp 2 (fun a =>
      dcPackedOut labN Bd P i
        (Fin.snoc a ((step a)^[H (a 0)] (c0 a)))) :=
    RegComp.of_eq (fun _ => rfl) (RegComp.comp hout (regComp_snocArgs hiter2))
  refine RegComp.of_eq (fun a => ?_) hfinal
  have hrun : (step a)^[H (a 0)] (c0 a) =
      dcPack (descentRadix Bd P a)
        (dcRun (labN (a 0)) (H (a 0)) (dcInit (P (a 0)) (a 1))) :=
    dcPackedRun_eq hinv a (H (a 0))
  have hRpos : 0 < descentRadix Bd P a := by
    unfold descentRadix
    omega
  have hdecode := dcUnpack_dcPack hRpos (dcRun_digit_lt hinv a (H (a 0)))
  simp only [dcPackedOut, Fin.init_snoc, Fin.snoc_last]
  rw [hrun, hdecode]

#print axioms Agafonov.Holzer.regComp_packDigits
#print axioms Agafonov.Holzer.regComp_descentRadix
#print axioms Agafonov.Holzer.regComp_dcInitPack
#print axioms Agafonov.Holzer.dcPack_digit
#print axioms Agafonov.Holzer.dcUnpack_dcPack
#print axioms Agafonov.Holzer.dcRun_pack_lt
#print axioms Agafonov.Holzer.dcPackedRun_eq
#print axioms Agafonov.Holzer.regComp_dcRunOut_of_packed
#print axioms Agafonov.Holzer.dcRun_pack_iterBound
#print axioms Agafonov.Holzer.regComp_dcPackedStep
#print axioms Agafonov.Holzer.regComp_dcPackedOut
#print axioms Agafonov.Holzer.DCReg.step
#print axioms Agafonov.Holzer.DCReg.out

end

end Agafonov.Holzer

