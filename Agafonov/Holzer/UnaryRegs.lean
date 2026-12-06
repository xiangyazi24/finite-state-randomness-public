module
public import Agafonov.Holzer.UnaryMacros
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section

/-!
# Gödel registers inside one counter

A register file `r : Fin R → ℕ` is stored in the counter `a` as `∏ p_i ^ r_i`
for distinct primes `p_i`; the counter `s` is scratch and is `0` before and
after every macro.
-/

namespace Agafonov.Holzer

open Logspace

/-- Layout of the register file: counters `a`, `s` and distinct primes. -/
structure RegLayout (K R : ℕ) where
  a : Fin K
  s : Fin K
  hne : a ≠ s
  p : Fin R → ℕ
  hp : ∀ i, (p i).Prime
  hinj : Function.Injective p

namespace RegLayout

variable {K R : ℕ} (L : RegLayout K R)

/-- The Gödel number of a register file. -/
def enc (r : Fin R → ℕ) : ℕ := ∏ i, L.p i ^ r i

/-- The product over the other registers. -/
def rest (i : Fin R) (r : Fin R → ℕ) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, L.p j ^ r j

theorem enc_eq (i : Fin R) (r : Fin R → ℕ) :
    L.enc r = L.p i ^ r i * L.rest i r :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem rest_update (i : Fin R) (r : Fin R → ℕ) (v : ℕ) :
    L.rest i (Function.update r i v) = L.rest i r := by
  unfold rest
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem enc_inc (i : Fin R) (r : Fin R → ℕ) :
    L.enc (Function.update r i (r i + 1)) = L.p i * L.enc r := by
  rw [L.enc_eq i, L.enc_eq i r, L.rest_update]
  simp only [Function.update_self]
  ring

theorem enc_dec (i : Fin R) (r : Fin R → ℕ) (h : 0 < r i) :
    L.enc r = L.p i * L.enc (Function.update r i (r i - 1)) := by
  have := L.enc_inc i (Function.update r i (r i - 1))
  rw [Function.update_idem, Function.update_self] at this
  have e : r i - 1 + 1 = r i := by omega
  rw [e, Function.update_eq_self] at this
  exact this

theorem not_dvd_rest (i : Fin R) (r : Fin R → ℕ) : ¬ L.p i ∣ L.rest i r := by
  unfold rest
  intro h
  obtain ⟨j, hj, hd⟩ := (Prime.dvd_finsetProd_iff (L.hp i).prime _).mp h
  have h1 : L.p i ∣ L.p j := (L.hp i).dvd_of_dvd_pow hd
  have h2 : L.p i = L.p j := (Nat.prime_dvd_prime_iff_eq (L.hp i) (L.hp j)).mp h1
  exact (Finset.ne_of_mem_erase hj) (L.hinj h2).symm

theorem enc_pos (r : Fin R → ℕ) : 0 < L.enc r :=
  Finset.prod_pos (fun i _ => pow_pos (L.hp i).pos _)

theorem enc_mod_zero_iff (i : Fin R) (r : Fin R → ℕ) :
    L.enc r % L.p i = 0 ↔ 0 < r i := by
  constructor
  · intro h
    by_contra hr
    have hr0 : r i = 0 := by omega
    have : L.enc r = L.rest i r := by rw [L.enc_eq i, hr0]; simp
    rw [this] at h
    exact L.not_dvd_rest i r (Nat.dvd_of_mod_eq_zero h)
  · intro h
    apply Nat.mod_eq_zero_of_dvd
    rw [L.enc_dec i r h]
    exact Dvd.intro _ rfl

end RegLayout

/-- Increment a register. -/
def regInc {K R : ℕ} (L : RegLayout K R) (i : Fin R) : HeadProg K Unit :=
  mulC (L.p i) L.a L.s

theorem regInc_det {K R : ℕ} (L : RegLayout K R) (i : Fin R) : HeadDet (regInc L i) :=
  mulC_det _ _ _

theorem ct_regInc {K R : ℕ} {w : List Bool} (L : RegLayout K R) (i : Fin R)
    (r : Fin R → ℕ) (c : Fin K → ℕ) (hA : c L.a = L.enc r) (hs : c L.s = 0)
    (hx : L.p i * L.enc r ≤ w.length + 1) :
    CTr w (regInc L i) c
      (fun _ c' => c' L.a = L.enc (Function.update r i (r i + 1)) ∧ c' L.s = 0 ∧
        ∀ m, m ≠ L.a → m ≠ L.s → c' m = c m) := by
  refine ct_weaken (ct_mul (w := w) (L.p i) L.a L.s L.hne c hs (by rw [hA]; exact hx)) ?_
  intro _ c' ⟨h1, h2, h3⟩
  exact ⟨by rw [h1, hA, L.enc_inc], h2, h3⟩

/-- Decrement a register when it is positive; the result tells whether it was. -/
def regDec {K R : ℕ} (L : RegLayout K R) (i : Fin R) : HeadProg K Bool :=
  headBind (divRemC (L.p i) (L.hp i).pos L.a L.s) (fun ρ =>
    if ρ.val = 0 then .ret true
    else headSeq (mulC (L.p i) L.a L.s) (headSeq (incN L.a ρ.val) (.ret false)))

theorem regDec_det {K R : ℕ} (L : RegLayout K R) (i : Fin R) : HeadDet (regDec L i) := by
  refine HeadDet.bind (divRemC_det _ _ _ _) ?_
  intro ρ
  by_cases h : ρ.val = 0
  · rw [ite_eq_left h]; exact HeadDet.ret _
  · rw [ite_eq_right h]
    exact headSeq_det (mulC_det _ _ _) (headSeq_det (incN_det _ _) (HeadDet.ret _))

theorem ct_regDec {K R : ℕ} {w : List Bool} (L : RegLayout K R) (i : Fin R)
    (r : Fin R → ℕ) (c : Fin K → ℕ) (hA : c L.a = L.enc r) (hs : c L.s = 0)
    (hx : L.enc r ≤ w.length + 1) :
    CTr w (regDec L i) c
      (fun b c' => (b = true ↔ 0 < r i) ∧
        c' L.a = L.enc (Function.update r i (r i - 1)) ∧ c' L.s = 0 ∧
        ∀ m, m ≠ L.a → m ≠ L.s → c' m = c m) := by
  refine ct_bind (A := fun ρ c' => c' L.a = c L.a / L.p i ∧ ρ.val = c L.a % L.p i ∧
      c' L.s = 0 ∧ ∀ m, m ≠ L.a → m ≠ L.s → c' m = c m)
    (ct_weaken (ct_divRem (w := w) (L.p i) (L.hp i).pos L.a L.s L.hne c hs
      (by rw [hA]; exact hx)) ?_) ?_
  · intro ρ c' ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro ρ c' hb ⟨h1, h2, h3, h4⟩
    by_cases hz : ρ.val = 0
    · rw [ite_eq_left hz]
      have hr : 0 < r i := (L.enc_mod_zero_iff i r).mp (by rw [← hA, ← h2]; exact hz)
      refine ct_ret ⟨⟨fun _ => hr, fun _ => rfl⟩, ?_, h3, h4⟩
      rw [h1, hA]
      have := L.enc_dec i r hr
      rw [this]
      exact Nat.mul_div_cancel_left _ (L.hp i).pos
    · rw [ite_eq_right hz]
      have hr : ¬ 0 < r i := fun h =>
        hz (by rw [h2, hA]; exact (L.enc_mod_zero_iff i r).mpr h)
      have hr0 : r i = 0 := by omega
      have hd : L.p i * c' L.a + ρ.val = c L.a := by
        rw [h1, h2]; exact Nat.div_add_mod (c L.a) (L.p i)
      have hxN : c L.a ≤ w.length + 1 := by rw [hA]; exact hx
      have hsa : L.s ≠ L.a := fun h => L.hne h.symm
      refine ct_seq (A := fun c'' => c'' L.a = L.p i * c' L.a ∧ c'' L.s = 0 ∧
          ∀ m, m ≠ L.a → m ≠ L.s → c'' m = c' m)
        (ct_mul (w := w) (L.p i) L.a L.s L.hne c' h3 (by omega)) ?_
      intro c'' _ ⟨g1, g2, g3⟩
      refine ct_seq (A := fun c''' => c''' L.a = c'' L.a + ρ.val ∧ c''' L.s = 0 ∧
          ∀ m, m ≠ L.a → m ≠ L.s → c''' m = c'' m)
        (ct_weaken (ct_incN (w := w) L.a ρ.val c'' (by omega)) ?_) ?_
      · intro _ c''' ⟨k1, k2⟩
        exact ⟨k1, by rw [k2 L.s hsa]; exact g2, fun m hm1 hm2 => k2 m hm1⟩
      · intro c''' _ ⟨k1, k2, k3⟩
        have hup : Function.update r i (r i - 1) = r := by
          funext j
          by_cases hj : j = i
          · subst hj; simp [hr0]
          · rw [Function.update_of_ne hj]
        refine ct_ret ?_
        refine ⟨⟨fun h => absurd h (by decide), fun h => absurd h hr⟩, ?_, k2, ?_⟩
        · rw [hup, k1, g1, ← hA]
          exact hd
        · intro m hm1 hm2
          rw [k3 m hm1 hm2, g3 m hm1 hm2]
          exact h4 m hm1 hm2

end Agafonov.Holzer
