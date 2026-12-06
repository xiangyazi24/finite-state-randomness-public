module
public import Agafonov.Holzer.UniformDescentReg
public import Agafonov.Holzer.UniformCursorInv
public import Agafonov.Holzer.UniformStreamCodes
@[expose] public section

/-!
# Register computability of the numerical cursor step

Holzer (2002), Theorem 8. Cursor descriptions whose seven fields are register
computable are closed under conditionals, and the numerical child and label
maps of the cursor are register computable once the environment is.
-/

namespace Agafonov.Holzer

noncomputable section

variable {r : ℕ}

/-- The seven fields of a cursor description, in order. -/
def curField (i : Fin 7) (x : CurN) : ℕ :=
  if i.val = 0 then x.kd else
  if i.val = 1 then x.ua else
  if i.val = 2 then x.ub else
  if i.val = 3 then x.uc else
  if i.val = 4 then x.ud else
  if i.val = 5 then x.ue else x.uf

/-- A cursor description whose seven fields are register computable. -/
abbrev CReg (S : (Fin r → ℕ) → CurN) : Prop :=
  ProjReg (fun (i : Fin 7) (x : CurN) => curField i x) S

theorem CReg.mk {kd ua ub uc ud ue uf : (Fin r → ℕ) → ℕ}
    (hkd : RegComp r kd) (hua : RegComp r ua) (hub : RegComp r ub) (huc : RegComp r uc)
    (hud : RegComp r ud) (hue : RegComp r ue) (huf : RegComp r uf) :
    CReg (fun y => (⟨kd y, ua y, ub y, uc y, ud y, ue y, uf y⟩ : CurN)) := by
  intro i
  fin_cases i
  · exact RegComp.of_eq (fun _ => rfl) hkd
  · exact RegComp.of_eq (fun _ => rfl) hua
  · exact RegComp.of_eq (fun _ => rfl) hub
  · exact RegComp.of_eq (fun _ => rfl) huc
  · exact RegComp.of_eq (fun _ => rfl) hud
  · exact RegComp.of_eq (fun _ => rfl) hue
  · exact RegComp.of_eq (fun _ => rfl) huf

theorem CReg.const (x : CurN) : CReg (fun _ : Fin r → ℕ => x) :=
  CReg.mk (RegComp.const r x.kd) (RegComp.const r x.ua) (RegComp.const r x.ub)
    (RegComp.const r x.uc) (RegComp.const r x.ud) (RegComp.const r x.ue)
    (RegComp.const r x.uf)

section Fields

variable {c : (Fin r → ℕ) → CurN}

theorem CReg.kd (hc : CReg c) : RegComp r (fun y => (c y).kd) :=
  RegComp.of_eq (fun _ => rfl) (hc 0)
theorem CReg.ua (hc : CReg c) : RegComp r (fun y => (c y).ua) :=
  RegComp.of_eq (fun _ => rfl) (hc 1)
theorem CReg.ub (hc : CReg c) : RegComp r (fun y => (c y).ub) :=
  RegComp.of_eq (fun _ => rfl) (hc 2)
theorem CReg.uc (hc : CReg c) : RegComp r (fun y => (c y).uc) :=
  RegComp.of_eq (fun _ => rfl) (hc 3)
theorem CReg.ud (hc : CReg c) : RegComp r (fun y => (c y).ud) :=
  RegComp.of_eq (fun _ => rfl) (hc 4)
theorem CReg.ue (hc : CReg c) : RegComp r (fun y => (c y).ue) :=
  RegComp.of_eq (fun _ => rfl) (hc 5)
theorem CReg.uf (hc : CReg c) : RegComp r (fun y => (c y).uf) :=
  RegComp.of_eq (fun _ => rfl) (hc 6)

end Fields

/-- An environment whose numerical data are register computable, uniformly in the
arguments of the data functions. -/
structure EnvReg (E : (Fin r → ℕ) → CurEnv) : Prop where
  b : RegComp r (fun y => (E y).b)
  dep : RegComp r (fun y => (E y).dep)
  hgt : RegComp r (fun y => (E y).hgt)
  st : RegComp r (fun y => (E y).st)
  acc : ∀ {u : (Fin r → ℕ) → ℕ}, RegComp r u → RegComp r (fun y => (E y).acc (u y))
  leaf : ∀ {a l s t : (Fin r → ℕ) → ℕ}, RegComp r a → RegComp r l → RegComp r s →
    RegComp r t → CReg (fun y => (E y).leaf (a y) (l y) (s y) (t y))

theorem CReg.icur {E : (Fin r → ℕ) → CurEnv} (hE : EnvReg E)
    {h a len s t : (Fin r → ℕ) → ℕ} (hh : RegComp r h) (ha : RegComp r a)
    (hl : RegComp r len) (hs : RegComp r s) (ht : RegComp r t) :
    CReg (fun y => icurN (E y) (h y) (a y) (len y) (s y) (t y)) := by
  unfold icurN
  refine ProjReg.ite (IndReg.or (IndReg.eq hh (RegComp.const r 0))
    (IndReg.le hl (RegComp.const r 1))) (hE.leaf ha hl hs ht) ?_
  exact CReg.mk (RegComp.const r 8) (RegComp.sub hh (RegComp.const r 1)) ha hl hs ht
    (RegComp.const r 0)

theorem CReg.child {E : (Fin r → ℕ) → CurEnv} (hE : EnvReg E)
    {x : (Fin r → ℕ) → CurN} (hx : CReg x) {bt : (Fin r → ℕ) → ℕ} (hbt : RegComp r bt) :
    CReg (fun y => childN (E y) (x y) (bt y)) := by
  have K := hx.kd
  have A := hx.ua
  have B := hx.ub
  have C := hx.uc
  have D := hx.ud
  have F := hx.ue
  have G := hx.uf
  have c : ∀ k : ℕ, RegComp r (fun _ => k) := fun k => RegComp.const r k
  have hb0 : IndReg (fun y => bt y = 0) := IndReg.eq hbt (c 0)
  have hC2 : RegComp r (fun y => (x y).uc / 2) := RegComp.div C (c 2)
  unfold childN
  refine ProjReg.ite (IndReg.or (IndReg.eq K (c 0)) (IndReg.eq K (c 1)))
    (CReg.const absentN) ?_
  refine ProjReg.ite (IndReg.eq K (c 2))
    (ProjReg.ite hb0 (CReg.mk (c 1) A (c 0) (c 0) (c 0) (c 0) (c 0)) (CReg.const absentN)) ?_
  refine ProjReg.ite (IndReg.eq K (c 3))
    (ProjReg.ite hb0 (CReg.mk (c 0) B (c 0) (c 0) (c 0) (c 0) (c 0))
      (CReg.mk (c 2) A (c 0) (c 0) (c 0) (c 0) (c 0))) ?_
  refine ProjReg.ite (IndReg.eq K (c 4))
    (ProjReg.ite hb0 (CReg.mk (c 0) B (c 0) (c 0) (c 0) (c 0) (c 0))
      (CReg.mk (c 1) A (c 0) (c 0) (c 0) (c 0) (c 0))) ?_
  refine ProjReg.ite (IndReg.eq K (c 5))
    (ProjReg.ite hb0 (CReg.mk (c 3) A B (c 0) (c 0) (c 0) (c 0))
      (CReg.mk (c 4) A C (c 0) (c 0) (c 0) (c 0))) ?_
  refine ProjReg.ite (IndReg.eq K (c 6))
    (ProjReg.ite (IndReg.le hE.b A) (CReg.const absentN)
      (ProjReg.ite hb0 (CReg.mk (c 7) A (c 0) (c 0) (c 0) (c 0) (c 0))
        (CReg.mk (c 6) (RegComp.add A (c 1)) (c 0) (c 0) (c 0) (c 0) (c 0)))) ?_
  refine ProjReg.ite (IndReg.eq K (c 7))
    (ProjReg.ite hb0 (CReg.mk (c 0) (hE.acc A) (c 0) (c 0) (c 0) (c 0) (c 0))
      (CReg.icur hE hE.hgt (c 0) hE.dep hE.st A)) ?_
  refine ProjReg.ite (IndReg.eq K (c 8))
    (ProjReg.ite (IndReg.le hE.b G) (CReg.const absentN)
      (ProjReg.ite hb0 (CReg.mk (c 9) A B C D F G)
        (CReg.mk (c 8) A B C D F (RegComp.add G (c 1))))) ?_
  refine ProjReg.ite (IndReg.eq K (c 9))
    (ProjReg.ite hb0 (CReg.icur hE A B hC2 D G)
      (CReg.icur hE A (RegComp.add B hC2) (RegComp.sub C hC2) G F)) ?_
  exact CReg.const absentN

/-- The label of a numerical cursor description is register computable. -/
theorem regComp_labelN {bb : (Fin r → ℕ) → ℕ} {x : (Fin r → ℕ) → CurN}
    (hb : RegComp r bb) (hx : CReg x) : RegComp r (fun y => labelN (bb y) (x y)) := by
  have K := hx.kd
  have A := hx.ua
  have G := hx.uf
  have c : ∀ k : ℕ, RegComp r (fun _ => k) := fun k => RegComp.const r k
  unfold labelN
  refine RegComp.ite (IndReg.eq K (c 0)) (RegComp.add (c 1) A) ?_
  refine RegComp.ite (IndReg.eq K (c 1)) (RegComp.add (c 6) A) ?_
  refine RegComp.ite (IndReg.eq K (c 2)) (c 3) ?_
  refine RegComp.ite (IndReg.or (IndReg.eq K (c 3)) (IndReg.or (IndReg.eq K (c 4))
    (IndReg.or (IndReg.eq K (c 7)) (IndReg.eq K (c 9))))) (c 4) ?_
  refine RegComp.ite (IndReg.eq K (c 5)) (c 5) ?_
  refine RegComp.ite (IndReg.eq K (c 6))
    (RegComp.ite (IndReg.le hb A) (c 1) (c 5)) ?_
  exact RegComp.ite (IndReg.eq K (c 8)) (RegComp.ite (IndReg.le hb G) (c 1) (c 5)) (c 0)

end

end Agafonov.Holzer
