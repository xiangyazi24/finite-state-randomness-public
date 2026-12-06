module
public import Agafonov.Holzer.UniformCursorReg
public import Agafonov.Holzer.UniformHeightReg
@[expose] public section

/-!
# The environment of an indexable stream is register computable

Holzer (2002), Theorem 8. The width, the depth, the height, the start, the
acceptance table and the leaf templates of a stream with indexable descriptors
are register computable functions of the length and of the template arguments.
-/

namespace Agafonov.Holzer

noncomputable section

variable {r : ℕ}

theorem regComp_unary' {g : ℕ → ℕ} (hg : HolzerIndexedUnary g)
    {ν : (Fin r → ℕ) → ℕ} (hν : RegComp r ν) : RegComp r (fun y => g (ν y)) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.comp (g := fun _ => ν) (regComp_of_lindexed hg) (fun _ => hν))

theorem regComp_binary' {g : ℕ → ℕ → ℕ} (hg : HolzerIndexedBinary g)
    {ν a : (Fin r → ℕ) → ℕ} (hν : RegComp r ν) (ha : RegComp r a) :
    RegComp r (fun y => g (ν y) (a y)) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.comp (g := ![ν, a]) (regComp_of_lindexed hg)
      (fun i => by fin_cases i; exact hν; exact ha))

theorem log_via (d : ℕ) : Nat.log 2 d = Nat.log 2 (2 * d + 1) - 1 := by
  by_cases hd : d = 0
  · subst hd; simp
  · have h := Nat.log_of_one_lt_of_le (b := 2) (n := 2 * d + 1) (by norm_num) (by omega)
    have e : (2 * d + 1) / 2 = d := by omega
    rw [e] at h
    omega

theorem regComp_logSucc {d : (Fin r → ℕ) → ℕ} (hd : RegComp r d) :
    RegComp r (fun y => Nat.log 2 (d y) + 1) := by
  have h1 : RegComp r (fun y => Nat.log 2 (2 * d y + 1)) :=
    RegComp.of_eq (fun _ => rfl)
      (RegComp.comp (g := fun _ => fun y => 2 * d y) regComp_barringtonLog
        (fun _ => RegComp.mul (RegComp.const r 2) hd))
  refine RegComp.of_eq (fun y => ?_)
    (RegComp.add (RegComp.sub h1 (RegComp.const r 1)) (RegComp.const r 1))
  rw [log_via (d y)]

theorem regComp_decN (S : CWStreamSpec) {c s : (Fin r → ℕ) → ℕ}
    (hc : RegComp r c) (hs : RegComp r s) :
    RegComp r (fun y => decN S.b (c y) (s y)) := by
  have hf : RegComp r (fun y => s y + S.b * c y) :=
    RegComp.add hs (RegComp.mul (RegComp.const r S.b) hc)
  have tab := RegComp.table hf (fun i => decN S.b (i / S.b) (i % S.b)) (S.b * S.b ^ S.b)
  have prod := RegComp.mul
    (RegComp.mul (RegComp.indLt hs (RegComp.const r S.b))
      (RegComp.indLt hc (RegComp.const r (S.b ^ S.b)))) tab
  refine RegComp.of_eq (fun y => ?_) prod
  by_cases h1 : s y < S.b
  · by_cases h2 : c y < S.b ^ S.b
    · have hlt : s y + S.b * c y < S.b * S.b ^ S.b := state_pack_lt _ _ _ h1 h2
      have hq : 0 < S.b := by omega
      simp only [ite_eq_left h1, ite_eq_left h2, ite_eq_left hlt, state_pack_div hq _ _ h1,
        state_pack_mod _ _ h1, one_mul]
    · simp [decN, h1, h2]
  · simp [decN, h1]

theorem streamEnv_reg (S : CWStreamSpec) (hS : CWStreamIndexable S)
    {ν : (Fin r → ℕ) → ℕ} (hν : RegComp r ν) :
    EnvReg (fun y => streamEnv S (ν y)) := by
  have hdep : RegComp r (fun y => S.depth (ν y)) := regComp_unary' hS.1 hν
  have c : ∀ k : ℕ, RegComp r (fun _ => k) := fun k => RegComp.const r k
  refine ⟨c S.b, hdep, regComp_logSucc hdep, c S.start.val, ?_, ?_⟩
  · intro u hu
    have tab := RegComp.table hu (accN S) S.b
    refine RegComp.of_eq (fun y => ?_) tab
    by_cases h : u y < S.b
    · simp only [ite_eq_left h]
      rfl
    · simp [h, streamEnv, accN]
  · intro a l s t ha hl hs ht
    have htag := regComp_binary' hS.2.1 hν ha
    have haddr := regComp_binary' hS.2.2.1 hν ha
    have hc0 := regComp_binary' hS.2.2.2.1 hν ha
    have hc1 := regComp_binary' hS.2.2.2.2 hν ha
    have hd0 := regComp_decN S hc0 hs
    have hd1 := regComp_decN S hc1 hs
    change CReg (fun y => leafN S (ν y) (a y) (l y) (s y) (t y))
    unfold leafN
    refine ProjReg.ite (IndReg.or (IndReg.eq hl (c 0)) (IndReg.not (IndReg.lt ha hdep)))
      (CReg.mk (c 0) (RegComp.ite (IndReg.eq ht hs) (c 1) (c 0)) (c 0) (c 0) (c 0) (c 0)
        (c 0)) ?_
    refine ProjReg.ite (IndReg.eq htag (c 0))
      (CReg.mk (c 0) (RegComp.ite (IndReg.eq ht hd0) (c 1) (c 0)) (c 0) (c 0) (c 0) (c 0)
        (c 0))
      (CReg.mk (c 5) haddr (RegComp.ite (IndReg.eq ht hd0) (c 1) (c 0))
        (RegComp.ite (IndReg.eq ht hd1) (c 1) (c 0)) (c 0) (c 0) (c 0))

end

end Agafonov.Holzer
