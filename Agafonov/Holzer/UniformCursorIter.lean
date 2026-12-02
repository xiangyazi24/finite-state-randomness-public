import Agafonov.Holzer.UniformCursorStreamReg
import Agafonov.Holzer.UniformDescentReg

/-!
# The address scan as a register-computable iteration

Holzer (2002), Theorem 8. The numerical cursor and the scan counter are packed
into eight digits of one natural number; one scan step is a register-computable
map on the packed state, and the packed run is a bounded iteration.  The label
of the uniform stream formula decoder is then a register-computable function of
the length and of the position.
-/

namespace Agafonov.Holzer

noncomputable section

open scoped BigOperators

/-- The eight digits of a cursor and a scan counter. -/
def curDig (x : CurN) (P : ℕ) : Fin 8 → ℕ := ![x.kd, x.ua, x.ub, x.uc, x.ud, x.ue, x.uf, P]

/-- The packed cursor with its scan counter. -/
def curPack (R : ℕ) (x : CurN) (P : ℕ) : ℕ := packDigits R (curDig x P)

/-- Decode the eight radix digits. -/
def curUnpack (R X : ℕ) : CurN × ℕ :=
  (⟨X / R ^ 0 % R, X / R ^ 1 % R, X / R ^ 2 % R, X / R ^ 3 % R, X / R ^ 4 % R,
    X / R ^ 5 % R, X / R ^ 6 % R⟩, X / R ^ 7 % R)

theorem curDig_lt {x : CurN} {P R M dep : ℕ} (hx : NumOK M dep x) (hP : P < R) (hM : M < R)
    (h11 : 11 ≤ M) : ∀ i, curDig x P i < R := by
  have h0 := hx.kd
  have h1 := hx.ua
  have h2 := hx.ub
  have h3 := hx.uc
  have h4 := hx.ud
  have h5 := hx.ue
  have h6 := hx.uf
  intro i
  fin_cases i
  · show x.kd < R
    omega
  · show x.ua < R
    omega
  · show x.ub < R
    omega
  · show x.uc < R
    omega
  · show x.ud < R
    omega
  · show x.ue < R
    omega
  · show x.uf < R
    omega
  · exact hP

theorem curUnpack_curPack {R : ℕ} {x : CurN} {P : ℕ} (hR : 0 < R)
    (hd : ∀ i, curDig x P i < R) : curUnpack R (curPack R x P) = (x, P) := by
  have key : ∀ i : Fin 8, curPack R x P / R ^ i.val % R = curDig x P i :=
    packDigits_digit hR (curDig x P) hd
  have h0 : curPack R x P / R ^ 0 % R = x.kd := key 0
  have h1 : curPack R x P / R ^ 1 % R = x.ua := key 1
  have h2 : curPack R x P / R ^ 2 % R = x.ub := key 2
  have h3 : curPack R x P / R ^ 3 % R = x.uc := key 3
  have h4 : curPack R x P / R ^ 4 % R = x.ud := key 4
  have h5 : curPack R x P / R ^ 5 % R = x.ue := key 5
  have h6 : curPack R x P / R ^ 6 % R = x.uf := key 6
  have h7 : curPack R x P / R ^ 7 % R = P := key 7
  have : curUnpack R (curPack R x P) = (⟨x.kd, x.ua, x.ub, x.uc, x.ud, x.ue, x.uf⟩, P) := by
    unfold curUnpack
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  exact this

/-- The new cursor of one scan step. -/
def curNext (E : CurEnv) (p : ℕ) (x : CurN) (P : ℕ) : CurN :=
  if 2 ≤ P then childN E x (p / (P / 2) % 2) else x

/-- The new counter of one scan step. -/
def curNextP (P : ℕ) : ℕ := if 2 ≤ P then P / 2 else P

theorem pathStep_eq (E : CurEnv) (p : ℕ) (x : CurN) (P : ℕ) :
    pathStep E p (x, P) = (curNext E p x P, curNextP P) := by
  unfold pathStep curNext curNextP
  split_ifs <;> rfl

/-- One scan step on packed states. -/
def curPackedStep (E : CurEnv) (p R X : ℕ) : ℕ :=
  curPack R (curNext E p (curUnpack R X).1 (curUnpack R X).2) (curNextP (curUnpack R X).2)

theorem curPackedStep_pack {E : CurEnv} {p R M : ℕ} (hE : EnvBnd M E) (hR : M + p + 2 ≤ R)
    (s : CurN × ℕ) (hx : NumOK M E.dep s.1) (hP : s.2 ≤ p + 1) :
    curPackedStep E p R (curPack R s.1 s.2) = curPack R (pathStep E p s).1 (pathStep E p s).2 := by
  obtain ⟨x, P⟩ := s
  have hd : ∀ i, curDig x P i < R := curDig_lt hx (by simp only at hP; omega) (by omega) hE.M11
  have hR0 : 0 < R := by omega
  unfold curPackedStep
  rw [curUnpack_curPack hR0 hd, pathStep_eq]
  try rfl

theorem curPacked_iter {E : CurEnv} {p R M : ℕ} (hE : EnvBnd M E) (hR : M + p + 2 ≤ R) (i : ℕ) :
    (curPackedStep E p R)^[i] (curPack R (pathRun E p 0).1 (pathRun E p 0).2) =
      curPack R (pathRun E p i).1 (pathRun E p i).2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have hrun : pathRun E p (i + 1) = pathStep E p (pathRun E p i) := by
        unfold pathRun
        exact Function.iterate_succ_apply' _ _ _
      have hok := pathRun_ok hE p i
      calc (curPackedStep E p R)^[i + 1] (curPack R (pathRun E p 0).1 (pathRun E p 0).2)
          = curPackedStep E p R ((curPackedStep E p R)^[i]
              (curPack R (pathRun E p 0).1 (pathRun E p 0).2)) :=
            Function.iterate_succ_apply' _ _ _
        _ = curPackedStep E p R (curPack R (pathRun E p i).1 (pathRun E p i).2) := by rw [ih]
        _ = curPack R (pathStep E p (pathRun E p i)).1 (pathStep E p (pathRun E p i)).2 :=
            curPackedStep_pack hE hR _ hok.1 hok.2
        _ = curPack R (pathRun E p (i + 1)).1 (pathRun E p (i + 1)).2 := by rw [hrun]

theorem regComp_packDigits8 {r : ℕ} {R : (Fin r → ℕ) → ℕ} {d : Fin 8 → (Fin r → ℕ) → ℕ}
    (hR : RegComp r R) (hd : ∀ i, RegComp r (d i)) :
    RegComp r (fun a => packDigits (R a) (fun i => d i a)) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.finsum (fun i => RegComp.mul (RegComp.powc hR i.val) (hd i)))

theorem regComp_curPackedStep {r : ℕ} (S : CWStreamSpec) (hS : CWStreamIndexable S)
    {ν p R X : (Fin r → ℕ) → ℕ} (hν : RegComp r ν) (hp : RegComp r p) (hR : RegComp r R)
    (hX : RegComp r X) :
    RegComp r (fun y => curPackedStep (streamEnv S (ν y)) (p y) (R y) (X y)) := by
  have hE := streamEnv_reg S hS hν
  have d : ∀ k : ℕ, RegComp r (fun y => X y / R y ^ k % R y) :=
    fun k => regComp_radixDigit hR hX k
  have hx : CReg (fun y => (curUnpack (R y) (X y)).1) :=
    CReg.mk (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6)
  have hP : RegComp r (fun y => (curUnpack (R y) (X y)).2) := d 7
  have hc2 : IndReg (fun y => 2 ≤ (curUnpack (R y) (X y)).2) :=
    IndReg.le (RegComp.const r 2) hP
  have hhalf : RegComp r (fun y => (curUnpack (R y) (X y)).2 / 2) :=
    RegComp.div hP (RegComp.const r 2)
  have hbt : RegComp r (fun y => p y / ((curUnpack (R y) (X y)).2 / 2) % 2) :=
    RegComp.mod (RegComp.div hp hhalf) (RegComp.const r 2)
  have hxn : CReg (fun y => curNext (streamEnv S (ν y)) (p y) (curUnpack (R y) (X y)).1
      (curUnpack (R y) (X y)).2) := by
    unfold curNext
    exact ProjReg.ite hc2 (CReg.child hE hx hbt) hx
  have hPn : RegComp r (fun y => curNextP (curUnpack (R y) (X y)).2) := by
    unfold curNextP
    exact RegComp.ite hc2 hhalf hP
  have hd : ∀ i : Fin 8, RegComp r (fun y => curDig (curNext (streamEnv S (ν y)) (p y)
      (curUnpack (R y) (X y)).1 (curUnpack (R y) (X y)).2)
      (curNextP (curUnpack (R y) (X y)).2) i) := by
    intro i
    fin_cases i
    · exact RegComp.of_eq (fun _ => rfl) hxn.kd
    · exact RegComp.of_eq (fun _ => rfl) hxn.ua
    · exact RegComp.of_eq (fun _ => rfl) hxn.ub
    · exact RegComp.of_eq (fun _ => rfl) hxn.uc
    · exact RegComp.of_eq (fun _ => rfl) hxn.ud
    · exact RegComp.of_eq (fun _ => rfl) hxn.ue
    · exact RegComp.of_eq (fun _ => rfl) hxn.uf
    · exact RegComp.of_eq (fun _ => rfl) hPn
  exact RegComp.of_eq (fun _ => rfl) (regComp_packDigits8 hR hd)

theorem doubleStep_iter_le (p i : ℕ) : (doubleStep p)^[i] 1 ≤ p + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (doubleStep p)^[i] 1 = X at ih ⊢
      unfold doubleStep
      split_ifs <;> omega

theorem regComp_pow2floor_one : RegComp 1 (fun a => pow2floor (a 0)) := by
  have hs : RegComp (1 + 1) (fun y => (fun (a : Fin 1 → ℕ) (X : ℕ) => doubleStep (a 0) X)
      (Fin.init y) (y (Fin.last 1))) :=
    RegComp.of_eq (fun _ => rfl)
      (RegComp.ite (IndReg.le (RegComp.mul (RegComp.const 2 2) (RegComp.coord 2 1))
        (RegComp.coord 2 0)) (RegComp.mul (RegComp.const 2 2) (RegComp.coord 2 1))
        (RegComp.coord 2 1))
  have hbd : ∀ (a : Fin 1 → ℕ) (t i : ℕ), i ≤ t →
      ((fun (a : Fin 1 → ℕ) (X : ℕ) => doubleStep (a 0) X) a)^[i]
        ((fun _ : Fin 1 → ℕ => 1) a) <
        rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin (1 + 1) → ℕ) ^ 1 := by
    intro a t i _
    have h1 : (doubleStep (a 0))^[i] 1 ≤ a 0 + 1 := doubleStep_iter_le (a 0) i
    have h2 := lt_rBase a 0
    rw [rBase_snoc, pow_one]
    exact lt_of_le_of_lt h1 (by omega)
  have hiter := RegComp.iter (r := 1) (step := fun (a : Fin 1 → ℕ) (X : ℕ) => doubleStep (a 0) X)
    (c0 := fun _ => 1) hs (RegComp.const 1 1) 1 le_rfl hbd
  exact RegComp.of_eq (fun _ => rfl) (RegComp.comp hiter (fun _ => RegComp.coord 1 0))

theorem regComp_snocArgs2 {s : ℕ} {f : (Fin s → ℕ) → ℕ} (hf : RegComp s f) :
    ∀ q : Fin (s + 1),
      RegComp s (fun a => (Fin.snoc (α := fun _ => ℕ) a (f a) : Fin (s + 1) → ℕ) q) := by
  intro q
  induction q using Fin.lastCases with
  | last => exact RegComp.of_eq (fun _ => by simp [Fin.snoc_last]) hf
  | cast j => exact RegComp.of_eq (fun _ => by simp) (RegComp.coord s j)

/-- The radix of the packed scan state. -/
def cwRf (S : CWStreamSpec) (a : Fin 2 → ℕ) : ℕ := curBound S (a 0) + a 1 + 2

/-- The packed scan step of the stream decoder. -/
def cwStep (S : CWStreamSpec) (a : Fin 2 → ℕ) (X : ℕ) : ℕ :=
  curPackedStep (streamEnv S (a 0)) (a 1) (cwRf S a) X

/-- The initial packed scan state. -/
def cwC0 (S : CWStreamSpec) (a : Fin 2 → ℕ) : ℕ :=
  curPack (cwRf S a) ⟨6, 0, 0, 0, 0, 0, 0⟩ (pow2floor (a 1))

theorem cwRun_eq (S : CWStreamSpec) (a : Fin 2 → ℕ) (i : ℕ) :
    (cwStep S a)^[i] (cwC0 S a) =
      curPack (cwRf S a) (pathRun (streamEnv S (a 0)) (a 1) i).1
        (pathRun (streamEnv S (a 0)) (a 1) i).2 :=
  curPacked_iter (streamEnv_bnd S (a 0)) (le_refl _) i

theorem cwRun_lt (S : CWStreamSpec) (a : Fin 2 → ℕ) (i : ℕ) :
    (cwStep S a)^[i] (cwC0 S a) < cwRf S a ^ 8 := by
  rw [cwRun_eq]
  have hok := pathRun_ok (streamEnv_bnd S (a 0)) (a 1) i
  have hM := (streamEnv_bnd S (a 0)).M11
  have hP : (pathRun (streamEnv S (a 0)) (a 1) i).2 < cwRf S a := by
    unfold cwRf
    have := hok.2
    omega
  have hMR : curBound S (a 0) < cwRf S a := by
    unfold cwRf
    omega
  exact packDigits_lt _ (curDig_lt hok.1 hP hMR hM)

theorem regComp_cwRf (S : CWStreamSpec) (hS : CWStreamIndexable S) : RegComp 2 (cwRf S) := by
  have hdep : RegComp 2 (fun y => S.depth (y 0)) := regComp_unary' hS.1 (RegComp.coord 2 0)
  exact RegComp.of_eq (fun _ => rfl)
    (RegComp.add
      (RegComp.add
        (RegComp.add
          (RegComp.add (RegComp.add (RegComp.coord 2 0) (RegComp.const 2 S.b)) hdep)
          (RegComp.const 2 11))
        (RegComp.coord 2 1))
      (RegComp.const 2 2))

theorem regComp_cwC0 (S : CWStreamSpec) (hS : CWStreamIndexable S) : RegComp 2 (cwC0 S) := by
  have hpf : RegComp 2 (fun a => pow2floor (a 1)) :=
    RegComp.of_eq (fun _ => rfl) (RegComp.comp regComp_pow2floor_one (fun _ => RegComp.coord 2 1))
  have hd : ∀ i : Fin 8, RegComp 2 (fun a => curDig ⟨6, 0, 0, 0, 0, 0, 0⟩ (pow2floor (a 1)) i) := by
    intro i
    fin_cases i
    · exact RegComp.of_eq (fun _ => rfl) (RegComp.const 2 6)
    · exact RegComp.of_eq (fun _ => rfl) (RegComp.const 2 0)
    · exact RegComp.of_eq (fun _ => rfl) (RegComp.const 2 0)
    · exact RegComp.of_eq (fun _ => rfl) (RegComp.const 2 0)
    · exact RegComp.of_eq (fun _ => rfl) (RegComp.const 2 0)
    · exact RegComp.of_eq (fun _ => rfl) (RegComp.const 2 0)
    · exact RegComp.of_eq (fun _ => rfl) (RegComp.const 2 0)
    · exact RegComp.of_eq (fun _ => rfl) hpf
  exact RegComp.of_eq (fun _ => rfl) (regComp_packDigits8 (regComp_cwRf S hS) hd)

theorem regComp_cwFinal (S : CWStreamSpec) (hS : CWStreamIndexable S) :
    RegComp 2 (fun a => (cwStep S a)^[a 1] (cwC0 S a)) := by
  have hRf := regComp_cwRf S hS
  have hRf3 : RegComp 3 (fun y => cwRf S (Fin.init y)) :=
    RegComp.of_eq (fun _ => rfl) (RegComp.comp hRf (fun i => RegComp.coord 3 i.castSucc))
  have hs3 : RegComp 3 (fun y => cwStep S (Fin.init y) (y (Fin.last 2))) :=
    RegComp.of_eq (fun _ => rfl)
      (regComp_curPackedStep S hS (r := 3) (ν := fun y => y 0) (p := fun y => y 1)
        (R := fun y => cwRf S (Fin.init y)) (X := fun y => y (Fin.last 2))
        (RegComp.coord 3 0) (RegComp.coord 3 1) hRf3 (RegComp.coord 3 (Fin.last 2)))
  obtain ⟨Q⟩ := hRf
  have hbd : ∀ (a : Fin 2 → ℕ) (t i : ℕ), i ≤ t →
      (cwStep S a)^[i] (cwC0 S a) <
        rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 3 → ℕ) ^ (8 * (Q.d + 1)) := by
    intro a t i _
    have hrad : cwRf S a < rBase a ^ (Q.d + 1) := Q.value_lt a
    have hbase : rBase a ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 3 → ℕ) := by
      rw [rBase_snoc]
      omega
    calc (cwStep S a)^[i] (cwC0 S a) < cwRf S a ^ 8 := cwRun_lt S a i
      _ < (rBase a ^ (Q.d + 1)) ^ 8 := Nat.pow_lt_pow_left hrad (by decide)
      _ = rBase a ^ (8 * (Q.d + 1)) := by rw [← pow_mul, Nat.mul_comm (Q.d + 1) 8]
      _ ≤ rBase (Fin.snoc (α := fun _ => ℕ) a t : Fin 3 → ℕ) ^ (8 * (Q.d + 1)) :=
          Nat.pow_le_pow_left hbase _
  have hiter : RegComp 3 (fun y =>
      (cwStep S (Fin.init y))^[y (Fin.last 2)] (cwC0 S (Fin.init y))) :=
    RegComp.iter hs3 (regComp_cwC0 S hS) (8 * (Q.d + 1)) (by omega) hbd
  exact RegComp.of_eq (fun a => by
      have h2 : (Fin.snoc (α := fun _ => ℕ) a (a 1) : Fin 3 → ℕ) (Fin.last 2) = a 1 :=
        Fin.snoc_last _ _
      simp only [Fin.init_snoc]
      exact congrArg (fun k => (cwStep S a)^[k] (cwC0 S a)) h2)
    (RegComp.comp hiter (regComp_snocArgs2 (RegComp.coord 2 1)))

/-- The label of the stream formula decoder is register computable
(Holzer, 2002, Theorem 8). -/
theorem regComp_cwStreamLabel (S : CWStreamSpec) (hS : CWStreamIndexable S) :
    RegComp 2 (fun a => cwStreamFormulaLabel S (a 0) (a 1)) := by
  have hRf := regComp_cwRf S hS
  have hX := regComp_cwFinal S hS
  have d : ∀ k : ℕ, RegComp 2 (fun a =>
      (cwStep S a)^[a 1] (cwC0 S a) / cwRf S a ^ k % cwRf S a) :=
    fun k => regComp_radixDigit hRf hX k
  have hx : CReg (fun a => (curUnpack (cwRf S a) ((cwStep S a)^[a 1] (cwC0 S a))).1) :=
    CReg.mk (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) (d 6)
  have hlab := regComp_labelN (RegComp.const 2 S.b) hx
  have hfin := RegComp.ite (IndReg.eq (RegComp.coord 2 1) (RegComp.const 2 0))
    (RegComp.const 2 0) hlab
  refine RegComp.of_eq (fun a => ?_) hfin
  rw [formulaLabel_numeric S (a 0) (streamEnv S (a 0)) (streamEnv_ok S (a 0)) (a 1)]
  by_cases hz : a 1 = 0
  · simp only [hz, if_true]
  · simp only [hz, if_false]
    have hok := pathRun_ok (streamEnv_bnd S (a 0)) (a 1) (a 1)
    have hM := (streamEnv_bnd S (a 0)).M11
    have hP : (pathRun (streamEnv S (a 0)) (a 1) (a 1)).2 < cwRf S a := by
      unfold cwRf
      have := hok.2
      omega
    have hMR : curBound S (a 0) < cwRf S a := by
      unfold cwRf
      omega
    have hR0 : 0 < cwRf S a := by omega
    have hdig := curDig_lt hok.1 hP hMR hM
    rw [cwRun_eq S a (a 1), curUnpack_curPack hR0 hdig]

/-- The graph of the stream formula decoder is in logspace, unconditionally. -/
theorem cwStreamFormulaGraphStatement : CWStreamFormulaGraphStatement := by
  intro S hS
  exact (lindexed_of_regComp (regComp_cwStreamLabel S hS)).2

#print axioms Agafonov.Holzer.cwStreamFormulaGraphStatement

end

end Agafonov.Holzer
