module
public import Agafonov.Holzer.UnaryRMHoare
@[expose] public section

/-!
# Register-machine macro library (register level)

Macros over the register file of `RMCmd` with `registerRun` specifications: clear, set, move, copy,
add, subtract, multiply, divide with remainder, comparisons and branching on registers.
Scratch registers must be `0` before and are `0` after.
-/


namespace Agafonov.Holzer

variable {R S B W M : ℕ}

local notation "upd" => Function.update

/-- decide pointwise update goals by case analysis on indices -/
macro "updsimp" "[" ids:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp only [Function.update_apply, Nat.add_mul, Nat.one_mul,
      Nat.zero_mul, Nat.sub_zero, Nat.zero_div, Nat.zero_mod, $ids,*];
    first
      | (split_ifs <;> first | omega | (simp_all; done) | (simp_all <;> omega))
      | omega
      | (simp_all; done)
      | (simp_all <;> omega)))

theorem upd_zero_of (x : Fin R → ℕ) (r : Fin R) (h : x r = 0) : upd x r 0 = x := by
  funext j
  updsimp []

theorem upd_upd_idem' (x : Fin R → ℕ) (a : Fin R) (v w : ℕ) :
    upd (upd x a v) a w = upd x a w := by
  funext j
  updsimp []

/-- A finite trajectory for a while loop, indexed by a ghost counter. -/
theorem countedWhile_run {r : Fin R} {c : RMCmd R S}
    (n : ℕ) (f : ℕ → (Fin R → ℕ))
    (hz : f n r = 0)
    (hp : ∀ i < n, 0 < f i r)
    (hs : ∀ i < n, registerRun B W M c (f i) (f (i + 1))) :
    registerRun B W M (.whileNZ r c) (f 0) (f n) := by
  have go : ∀ m i : ℕ, i + m = n →
      registerRun B W M (.whileNZ r c) (f i) (f n) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      have he : i = n := by omega
      subst i
      exact registerRun.while_done hz
    | succ m ih =>
      intro i hi
      have hlt : i < n := by omega
      exact registerRun.while_step (hp i hlt) (hs i hlt) (ih (i + 1) (by omega))
  exact go n 0 (by omega)

def repeatC (n : ℕ) (c : RMCmd R S) : RMCmd R S :=
  match n with
  | 0 => .skip
  | n + 1 => .seq (repeatC n c) c

theorem repeatC_run (n : ℕ) (c : RMCmd R S) (f : ℕ → (Fin R → ℕ))
    (h : ∀ i < n, registerRun B W M c (f i) (f (i + 1))) :
    registerRun B W M (repeatC n c) (f 0) (f n) := by
  induction n with
  | zero => exact registerRun.skip (f 0)
  | succ n ih =>
    exact registerRun.seq (ih (fun i hi => h i (by omega))) (h n (by omega))

def clearRegister (r : Fin R) : RMCmd R S := .whileNZ r (.dec r)

theorem clrR_run (r : Fin R) (x : Fin R → ℕ) :
    registerRun B W M (clearRegister r : RMCmd R S) x (upd x r 0) := by
  let f : ℕ → Fin R → ℕ := fun i => upd x r (x r - i)
  have hz : f (x r) r = 0 := by updsimp [f]
  have hp : ∀ i < x r, 0 < f i r := by
    intro i hi
    updsimp [f]
  have hs : ∀ i < x r, registerRun B W M (.dec r : RMCmd R S) (f i) (f (i + 1)) := by
    intro i hi
    have h := registerRun.dec (B := B) (W := W) (M := M) (S := S) r (f i)
    have he : upd (f i) r (f i r - 1) = f (i + 1) := by
      funext j
      updsimp [f]
    rw [he] at h
    exact h
  have h := countedWhile_run (B := B) (W := W) (M := M) (x r) f hz hp hs
  have h0 : f 0 = x := by
    funext j
    updsimp [f]
  have hn : f (x r) = upd x r 0 := by
    funext j
    updsimp [f]
  rw [h0, hn] at h
  exact h

def setC (r : Fin R) (n : ℕ) : RMCmd R S :=
  .seq (clearRegister r) (repeatC n (.inc r))

theorem incN_run (r : Fin R) (x : Fin R → ℕ) (n : ℕ)
    (hcap : x r + n ≤ W) :
    registerRun B W M (repeatC n (.inc r) : RMCmd R S) x (upd x r (x r + n)) := by
  let f : ℕ → Fin R → ℕ := fun i => upd x r (x r + i)
  have hs : ∀ i < n, registerRun B W M (.inc r : RMCmd R S) (f i) (f (i + 1)) := by
    intro i hi
    have hc : f i r < W := by updsimp [f]
    have h := registerRun.inc (B := B) (M := M) (S := S) hc
    have he : upd (f i) r (f i r + 1) = f (i + 1) := by
      funext j
      updsimp [f]
    rw [he] at h
    exact h
  have h := repeatC_run (B := B) (W := W) (M := M) n (.inc r) f hs
  have h0 : f 0 = x := by
    funext j
    updsimp [f]
  have hn : f n = upd x r (x r + n) := rfl
  rw [h0, hn] at h
  exact h

theorem setC_run (r : Fin R) (n : ℕ) (x : Fin R → ℕ) (hn : n ≤ W) :
    registerRun B W M (setC r n : RMCmd R S) x (upd x r n) := by
  have h1 := clrR_run (B := B) (W := W) (M := M) (S := S) r x
  have h2 := incN_run (B := B) (W := W) (M := M) (S := S) r (upd x r 0) n
    (by updsimp [])
  have he : upd (upd x r 0) r (upd x r 0 r + n) = upd x r n := by
    funext j
    updsimp []
  rw [he] at h2
  exact registerRun.seq h1 h2

def moveRegister (a b : Fin R) : RMCmd R S :=
  .whileNZ a (.seq (.dec a) (.inc b))

theorem moveR_run (a b : Fin R) (x : Fin R → ℕ)
    (hab : a ≠ b) (hcap : x a + x b ≤ W) :
    registerRun B W M (moveRegister a b : RMCmd R S) x
      (upd (upd x a 0) b (x b + x a)) := by
  let f : ℕ → Fin R → ℕ := fun i => upd (upd x a (x a - i)) b (x b + i)
  have h0 : f 0 = x := by
    funext j
    updsimp [f]
  have hn : f (x a) = upd (upd x a 0) b (x b + x a) := by
    funext j
    updsimp [f]
  have hz : f (x a) a = 0 := by updsimp [f]
  have hp : ∀ i < x a, 0 < f i a := by
    intro i hi
    updsimp [f]
  have hs : ∀ i < x a, registerRun B W M (.seq (.dec a) (.inc b) : RMCmd R S)
      (f i) (f (i + 1)) := by
    intro i hi
    let z := upd (f i) a (f i a - 1)
    have hc : z b < W := by updsimp [z, f]
    have h1 := registerRun.dec (B := B) (W := W) (M := M) (S := S) a (f i)
    have h2 : registerRun B W M (.inc b : RMCmd R S) z (upd z b (z b + 1)) :=
      registerRun.inc hc
    have he : upd z b (z b + 1) = f (i + 1) := by
      funext j
      updsimp [z, f]
    rw [he] at h2
    exact registerRun.seq h1 h2
  have h := countedWhile_run (B := B) (W := W) (M := M) (x a) f hz hp hs
  rw [h0, hn] at h
  exact h

def addRegisters (a b t : Fin R) : RMCmd R S :=
  .seq (.whileNZ a (.seq (.dec a) (.seq (.inc b) (.inc t)))) (moveRegister t a)

theorem addR_run (a b t : Fin R) (x : Fin R → ℕ)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (ht : x t = 0)
    (hcap : x a + x b ≤ W) :
    registerRun B W M (addRegisters a b t : RMCmd R S) x (upd x b (x b + x a)) := by
  let f : ℕ → Fin R → ℕ := fun i => upd (upd (upd x a (x a - i)) b (x b + i)) t i
  have h0 : f 0 = x := by
    funext j
    updsimp [f]
  have hz : f (x a) a = 0 := by updsimp [f]
  have hp : ∀ i < x a, 0 < f i a := by
    intro i hi
    updsimp [f]
  have hs : ∀ i < x a, registerRun B W M
      (.seq (.dec a) (.seq (.inc b) (.inc t)) : RMCmd R S) (f i) (f (i + 1)) := by
    intro i hi
    let z := upd (f i) a (f i a - 1)
    let v := upd z b (z b + 1)
    have h1 : registerRun B W M (.dec a : RMCmd R S) (f i) z :=
      registerRun.dec a (f i)
    have hc : z b < W := by updsimp [z, f]
    have h2 : registerRun B W M (.inc b : RMCmd R S) z v := registerRun.inc hc
    have htcap : v t < W := by updsimp [v, z, f]
    have h3 : registerRun B W M (.inc t : RMCmd R S) v (upd v t (v t + 1)) :=
      registerRun.inc htcap
    have he : upd v t (v t + 1) = f (i + 1) := by
      funext j
      updsimp [v, z, f]
    rw [he] at h3
    exact registerRun.seq h1 (registerRun.seq h2 h3)
  have hloop := countedWhile_run (B := B) (W := W) (M := M) (x a) f hz hp hs
  rw [h0] at hloop
  have hcap' : f (x a) t + f (x a) a ≤ W := by updsimp [f]
  have hrestore := moveR_run (B := B) (W := W) (M := M) (S := S) t a
    (f (x a)) (Ne.symm hat) hcap'
  have he : upd (upd (f (x a)) t 0) a (f (x a) a + f (x a) t) =
      upd x b (x b + x a) := by
    funext j
    updsimp [f]
  rw [he] at hrestore
  exact registerRun.seq hloop hrestore

def subtractRegisters (a b t : Fin R) : RMCmd R S :=
  .seq (.whileNZ a (.seq (.dec a) (.seq (.dec b) (.inc t)))) (moveRegister t a)

theorem subR_run (a b t : Fin R) (x : Fin R → ℕ)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (ht : x t = 0)
    (ha : x a ≤ W) (hb : x b ≤ W) :
    registerRun B W M (subtractRegisters a b t : RMCmd R S) x (upd x b (x b - x a)) := by
  let f : ℕ → Fin R → ℕ := fun i => upd (upd (upd x a (x a - i)) b (x b - i)) t i
  have h0 : f 0 = x := by
    funext j
    updsimp [f]
  have hz : f (x a) a = 0 := by updsimp [f]
  have hp : ∀ i < x a, 0 < f i a := by
    intro i hi
    updsimp [f]
  have hs : ∀ i < x a, registerRun B W M
      (.seq (.dec a) (.seq (.dec b) (.inc t)) : RMCmd R S) (f i) (f (i + 1)) := by
    intro i hi
    let z := upd (f i) a (f i a - 1)
    let v := upd z b (z b - 1)
    have h1 : registerRun B W M (.dec a : RMCmd R S) (f i) z :=
      registerRun.dec a (f i)
    have h2 : registerRun B W M (.dec b : RMCmd R S) z v := registerRun.dec b z
    have htcap : v t < W := by updsimp [v, z, f]
    have h3 : registerRun B W M (.inc t : RMCmd R S) v (upd v t (v t + 1)) :=
      registerRun.inc htcap
    have he : upd v t (v t + 1) = f (i + 1) := by
      funext j
      updsimp [v, z, f]
    rw [he] at h3
    exact registerRun.seq h1 (registerRun.seq h2 h3)
  have hloop := countedWhile_run (B := B) (W := W) (M := M) (x a) f hz hp hs
  rw [h0] at hloop
  have hcap' : f (x a) t + f (x a) a ≤ W := by updsimp [f]
  have hrestore := moveR_run (B := B) (W := W) (M := M) (S := S) t a
    (f (x a)) (Ne.symm hat) hcap'
  have he : upd (upd (f (x a)) t 0) a (f (x a) a + f (x a) t) =
      upd x b (x b - x a) := by
    funext j
    updsimp [f]
  rw [he] at hrestore
  exact registerRun.seq hloop hrestore

def copyRegister (a b t : Fin R) : RMCmd R S :=
  .seq (clearRegister b) (addRegisters a b t)

theorem copyR_run (a b t : Fin R) (x : Fin R → ℕ)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (ht : x t = 0) (ha : x a ≤ W) :
    registerRun B W M (copyRegister a b t : RMCmd R S) x (upd x b (x a)) := by
  have h1 := clrR_run (B := B) (W := W) (M := M) (S := S) b x
  have h2 := addR_run (B := B) (W := W) (M := M) (S := S) a b t (upd x b 0)
    hab hat hbt (by updsimp []) (by updsimp [])
  have he : upd (upd x b 0) b (upd x b 0 b + upd x b 0 a) = upd x b (x a) := by
    funext j
    updsimp []
  rw [he] at h2
  exact registerRun.seq h1 h2

def multiplyRegisters (a b c t u : Fin R) : RMCmd R S :=
  .seq (clearRegister c) (.seq (copyRegister a t u) (.whileNZ t (.seq (.dec t) (addRegisters b c u))))

theorem mulR_run (a b c t u : Fin R) (x : Fin R → ℕ)
    (_hab : a ≠ b) (hac : a ≠ c) (hat : a ≠ t) (hau : a ≠ u) (hbc : b ≠ c) (hbt : b ≠ t)
    (hbu : b ≠ u) (hct : c ≠ t) (hcu : c ≠ u) (htu : t ≠ u)
    (ht : x t = 0) (hu : x u = 0) (ha : x a ≤ W) (_hb : x b ≤ W)
    (hcap : x a * x b ≤ W) :
    registerRun B W M (multiplyRegisters a b c t u : RMCmd R S) x (upd x c (x a * x b)) := by
  let f : ℕ → Fin R → ℕ := fun i => upd (upd x c (i * x b)) t (x a - i)
  have h1 := clrR_run (B := B) (W := W) (M := M) (S := S) c x
  have h2 := copyR_run (B := B) (W := W) (M := M) (S := S) a t u (upd x c 0)
    hat hau htu (by updsimp []) (by updsimp [])
  have h0 : upd (upd x c 0) t (upd x c 0 a) = f 0 := by
    funext j
    updsimp [f]
  rw [h0] at h2
  have hz : f (x a) t = 0 := by updsimp [f]
  have hp : ∀ i < x a, 0 < f i t := by
    intro i hi
    updsimp [f]
  have hs : ∀ i < x a, registerRun B W M (.seq (.dec t) (addRegisters b c u) : RMCmd R S)
      (f i) (f (i + 1)) := by
    intro i hi
    let z := upd (f i) t (f i t - 1)
    have hdec : registerRun B W M (.dec t : RMCmd R S) (f i) z := registerRun.dec t (f i)
    have hmul : (i + 1) * x b ≤ W :=
      le_trans (Nat.mul_le_mul_right (x b) (by omega : i + 1 ≤ x a)) hcap
    have hmul' : i * x b + x b ≤ W := by
      have := hmul
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have hc' : z b + z c ≤ W := by updsimp [z, f]
    have hu' : z u = 0 := by updsimp [z, f]
    have hadd := addR_run (B := B) (W := W) (M := M) (S := S) b c u z
      hbc hbu hcu hu' hc'
    have he : upd z c (z c + z b) = f (i + 1) := by
      funext j
      updsimp [z, f]
    rw [he] at hadd
    exact registerRun.seq hdec hadd
  have hloop := countedWhile_run (B := B) (W := W) (M := M) (x a) f hz hp hs
  have he : f (x a) = upd x c (x a * x b) := by
    funext j
    updsimp [f]
  rw [he] at hloop
  exact registerRun.seq h1 (registerRun.seq h2 hloop)

theorem divMod_next_reset (i d : ℕ) (hd : 0 < d)
    (hr : i % d + 1 = d) :
    (i + 1) / d = i / d + 1 ∧ (i + 1) % d = 0 := by
  have h0 : i / d * d + i % d = i := by
    simpa only [Nat.mul_comm (i / d) d] using Nat.div_add_mod i d
  have hq : (i + 1) / d = i / d + 1 := by
    apply (Nat.div_eq_iff hd).2
    rw [Nat.add_mul, Nat.one_mul]
    constructor <;> omega
  have h1 : (i + 1) / d * d + (i + 1) % d = i + 1 := by
    simpa only [Nat.mul_comm ((i + 1) / d) d] using Nat.div_add_mod (i + 1) d
  rw [hq, Nat.add_mul, Nat.one_mul] at h1
  exact ⟨hq, by omega⟩

theorem divMod_next_keep (i d : ℕ) (hd : 0 < d)
    (hr : i % d + 1 < d) :
    (i + 1) / d = i / d ∧ (i + 1) % d = i % d + 1 := by
  have h0 : i / d * d + i % d = i := by
    simpa only [Nat.mul_comm (i / d) d] using Nat.div_add_mod i d
  have hq : (i + 1) / d = i / d := by
    apply (Nat.div_eq_iff hd).2
    constructor <;> omega
  have h1 : (i + 1) / d * d + (i + 1) % d = i + 1 := by
    simpa only [Nat.mul_comm ((i + 1) / d) d] using Nat.div_add_mod (i + 1) d
  rw [hq] at h1
  exact ⟨hq, by omega⟩

def resetDivisorCountdown (d qq rr u : Fin R) : RMCmd R S :=
  .seq (clearRegister rr) (.seq (.inc qq) (copyRegister d u rr))

def registerDivisionStep (d qq rr t u : Fin R) : RMCmd R S :=
  .seq (.dec t) (.seq (.dec u) (.seq (.inc rr)
    (.ifZ u (resetDivisorCountdown d qq rr u) .skip)))

def divModRegisters (a d qq rr t u : Fin R) : RMCmd R S :=
  .seq (clearRegister qq) (.seq (clearRegister rr)
    (.seq (copyRegister a t u) (.seq (copyRegister d u rr)
      (.seq (.whileNZ t (registerDivisionStep d qq rr t u)) (clearRegister u)))))

theorem divModR_run (a d qq rr t u : Fin R) (x : Fin R → ℕ)
    (_had : a ≠ d) (haqq : a ≠ qq) (harr : a ≠ rr) (hat : a ≠ t) (hau : a ≠ u)
    (hdqq : d ≠ qq) (hdrr : d ≠ rr) (hdt : d ≠ t) (hdu : d ≠ u) (hqqrr : qq ≠ rr)
    (hqqt : qq ≠ t) (hqqu : qq ≠ u) (hrrt : rr ≠ t) (hrru : rr ≠ u) (htu : t ≠ u)
    (hd : 0 < x d) (ha : x a ≤ W) (hdcap : x d ≤ W)
    (ht : x t = 0) (hu : x u = 0) :
    registerRun B W M (divModRegisters a d qq rr t u : RMCmd R S) x
      (upd (upd x qq (x a / x d)) rr (x a % x d)) := by
  let z0 := upd x qq 0
  let z1 := upd z0 rr 0
  let z2 := upd z1 t (x a)
  let f : ℕ → Fin R → ℕ := fun i =>
    upd (upd (upd (upd x qq (i / x d)) rr (i % x d)) t (x a - i))
      u (x d - i % x d)
  have h0 : registerRun B W M (clearRegister qq : RMCmd R S) x z0 := clrR_run qq x
  have h1 : registerRun B W M (clearRegister rr : RMCmd R S) z0 z1 := clrR_run rr z0
  have h2 : registerRun B W M (copyRegister a t u : RMCmd R S) z1 z2 := by
    have hsu : z1 u = 0 := by updsimp [z1, z0]
    have hsa : z1 a ≤ W := by updsimp [z1, z0]
    have hh := copyR_run (B := B) (W := W) (M := M) (S := S)
      a t u z1 hat hau htu hsu hsa
    have he : upd z1 t (z1 a) = z2 := by
      funext j
      updsimp [z2, z1, z0]
    rw [he] at hh
    exact hh
  have h3 : registerRun B W M (copyRegister d u rr : RMCmd R S) z2 (f 0) := by
    have hsr : z2 rr = 0 := by updsimp [z2, z1, z0]
    have hsd : z2 d ≤ W := by updsimp [z2, z1, z0]
    have hh := copyR_run (B := B) (W := W) (M := M) (S := S)
      d u rr z2 hdu hdrr (Ne.symm hrru) hsr hsd
    have he : upd z2 u (z2 d) = f 0 := by
      funext j
      updsimp [f, z2, z1, z0]
    rw [he] at hh
    exact hh
  have hz : f (x a) t = 0 := by updsimp [f]
  have hp : ∀ i < x a, 0 < f i t := by
    intro i hi
    updsimp [f]
  have hs : ∀ i < x a, registerRun B W M (registerDivisionStep d qq rr t u : RMCmd R S)
      (f i) (f (i + 1)) := by
    intro i hi
    have hm : i % x d < x d := Nat.mod_lt _ hd
    let z := upd (f i) t (f i t - 1)
    let v := upd z u (z u - 1)
    let p := upd v rr (v rr + 1)
    have htdec : registerRun B W M (.dec t : RMCmd R S) (f i) z := registerRun.dec t (f i)
    have hudec : registerRun B W M (.dec u : RMCmd R S) z v := registerRun.dec u z
    have hrcap : v rr < W := by updsimp [v, z, f]
    have hrinc : registerRun B W M (.inc rr : RMCmd R S) v p := registerRun.inc hrcap
    have hlast : registerRun B W M (.ifZ u (resetDivisorCountdown d qq rr u) .skip : RMCmd R S)
        p (f (i + 1)) := by
      by_cases hreset : i % x d + 1 = x d
      · obtain ⟨hq, hr⟩ := divMod_next_reset i (x d) hd hreset
        have hpu : p u = 0 := by updsimp [p, v, z, f]
        let q0 := upd p rr 0
        let q1 := upd q0 qq (q0 qq + 1)
        have hc0 : registerRun B W M (clearRegister rr : RMCmd R S) p q0 := clrR_run rr p
        have hdiv := Nat.div_le_self i (x d)
        have hcq : q0 qq < W := by updsimp [q0, p, v, z, f]
        have hc1 : registerRun B W M (.inc qq : RMCmd R S) q0 q1 := registerRun.inc hcq
        have hqr : q1 rr = 0 := by updsimp [q1, q0]
        have hqd : q1 d ≤ W := by updsimp [q1, q0, p, v, z, f]
        have hc2 := copyR_run (B := B) (W := W) (M := M) (S := S)
          d u rr q1 hdu hdrr (Ne.symm hrru) hqr hqd
        have he : upd q1 u (q1 d) = f (i + 1) := by
          funext j
          updsimp [q1, q0, p, v, z, f, hq, hr]
        rw [he] at hc2
        exact registerRun.ifZ_z hpu (registerRun.seq hc0 (registerRun.seq hc1 hc2))
      · have hrlt : i % x d + 1 < x d := by omega
        obtain ⟨hq, hr⟩ := divMod_next_keep i (x d) hd hrlt
        have hpu : 0 < p u := by updsimp [p, v, z, f]
        have he : p = f (i + 1) := by
          funext j
          updsimp [p, v, z, f, hq, hr]
        have hskip : registerRun B W M (.skip : RMCmd R S) p (f (i + 1)) := by
          rw [← he]
          exact registerRun.skip p
        exact registerRun.ifZ_nz hpu hskip
    exact registerRun.seq htdec (registerRun.seq hudec (registerRun.seq hrinc hlast))
  have hloop := countedWhile_run (B := B) (W := W) (M := M) (x a) f hz hp hs
  have hlast := clrR_run (B := B) (W := W) (M := M) (S := S) u (f (x a))
  have he : upd (f (x a)) u 0 = upd (upd x qq (x a / x d)) rr (x a % x d) := by
    funext j
    updsimp [f]
  rw [he] at hlast
  exact registerRun.seq h0 (registerRun.seq h1 (registerRun.seq h2
    (registerRun.seq h3 (registerRun.seq hloop hlast))))

def registerDifference (a b t0 t1 : Fin R) : RMCmd R S :=
  .seq (copyRegister a t0 t1) (subtractRegisters b t0 t1)

theorem diffR_run (a b t0 t1 : Fin R) (x : Fin R → ℕ)
    (hat0 : a ≠ t0) (hat1 : a ≠ t1) (hbt0 : b ≠ t0) (hbt1 : b ≠ t1)
    (ht0t1 : t0 ≠ t1) (hz1 : x t1 = 0) (ha : x a ≤ W) (hb : x b ≤ W) :
    registerRun B W M (registerDifference a b t0 t1 : RMCmd R S) x (upd x t0 (x a - x b)) := by
  let z := upd x t0 (x a)
  have h1 : registerRun B W M (copyRegister a t0 t1 : RMCmd R S) x z :=
    copyR_run a t0 t1 x hat0 hat1 ht0t1 hz1 ha
  have h2 := subR_run (B := B) (W := W) (M := M) (S := S)
    b t0 t1 z hbt0 hbt1 ht0t1 (by updsimp [z]) (by updsimp [z]) (by updsimp [z])
  have he : upd z t0 (z t0 - z b) = upd x t0 (x a - x b) := by
    funext j
    updsimp [z]
  rw [he] at h2
  exact registerRun.seq h1 h2

def ifRegisterLe (a b t0 t1 _t2 : Fin R) (c d : RMCmd R S) : RMCmd R S :=
  .seq (registerDifference a b t0 t1) (.ifZ t0 c (.seq (clearRegister t0) d))

def ifRegisterLt (a b t0 t1 t2 : Fin R) (c d : RMCmd R S) : RMCmd R S :=
  ifRegisterLe b a t0 t1 t2 d c

def ifRegisterEq (a b t0 t1 t2 : Fin R) (c d : RMCmd R S) : RMCmd R S :=
  ifRegisterLe a b t0 t1 t2 (ifRegisterLe b a t0 t1 t2 c d) d

theorem ifLeR_true (a b t0 t1 t2 : Fin R) (c d : RMCmd R S)
    (x y : Fin R → ℕ)
    (h : x a ≤ x b)
    (_hab : a ≠ b) (hat0 : a ≠ t0) (hat1 : a ≠ t1) (_hat2 : a ≠ t2) (hbt0 : b ≠ t0)
    (hbt1 : b ≠ t1) (_hbt2 : b ≠ t2) (ht0t1 : t0 ≠ t1) (_ht0t2 : t0 ≠ t2) (_ht1t2 : t1 ≠ t2)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (_hz2 : x t2 = 0)
    (ha : x a ≤ W) (hb : x b ≤ W)
    (hbranch : registerRun B W M c x y) :
    registerRun B W M (ifRegisterLe a b t0 t1 t2 c d) x y := by
  have h1 := diffR_run (B := B) (W := W) (M := M) (S := S)
    a b t0 t1 x hat0 hat1 hbt0 hbt1 ht0t1 hz1 ha hb
  have he : upd x t0 (x a - x b) = x := by
    rw [Nat.sub_eq_zero_of_le h]
    exact upd_zero_of x t0 hz0
  rw [he] at h1
  exact registerRun.seq h1 (registerRun.ifZ_z hz0 hbranch)

theorem ifLeR_false (a b t0 t1 t2 : Fin R) (c d : RMCmd R S)
    (x y : Fin R → ℕ)
    (h : ¬ x a ≤ x b)
    (_hab : a ≠ b) (hat0 : a ≠ t0) (hat1 : a ≠ t1) (_hat2 : a ≠ t2) (hbt0 : b ≠ t0)
    (hbt1 : b ≠ t1) (_hbt2 : b ≠ t2) (ht0t1 : t0 ≠ t1) (_ht0t2 : t0 ≠ t2) (_ht1t2 : t1 ≠ t2)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (_hz2 : x t2 = 0)
    (ha : x a ≤ W) (hb : x b ≤ W)
    (hbranch : registerRun B W M d x y) :
    registerRun B W M (ifRegisterLe a b t0 t1 t2 c d) x y := by
  let z := upd x t0 (x a - x b)
  have h1 : registerRun B W M (registerDifference a b t0 t1 : RMCmd R S) x z :=
    diffR_run a b t0 t1 x hat0 hat1 hbt0 hbt1 ht0t1 hz1 ha hb
  have hp : 0 < z t0 := by updsimp [z]
  have hclr := clrR_run (B := B) (W := W) (M := M) (S := S) t0 z
  have he : upd z t0 0 = x := by
    funext j
    updsimp [z]
  rw [he] at hclr
  exact registerRun.seq h1 (registerRun.ifZ_nz hp (registerRun.seq hclr hbranch))

theorem ifLtR_true (a b t0 t1 t2 : Fin R) (c d : RMCmd R S)
    (x y : Fin R → ℕ)
    (h : x a < x b)
    (hab : a ≠ b) (hat0 : a ≠ t0) (hat1 : a ≠ t1) (hat2 : a ≠ t2) (hbt0 : b ≠ t0)
    (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (ht0t1 : t0 ≠ t1) (ht0t2 : t0 ≠ t2) (ht1t2 : t1 ≠ t2)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (hz2 : x t2 = 0)
    (ha : x a ≤ W) (hb : x b ≤ W)
    (hbranch : registerRun B W M c x y) :
    registerRun B W M (ifRegisterLt a b t0 t1 t2 c d) x y := by
  exact ifLeR_false b a t0 t1 t2 d c x y (by omega)
    (Ne.symm hab) hbt0 hbt1 hbt2 hat0 hat1 hat2 ht0t1 ht0t2 ht1t2 hz0 hz1 hz2 hb ha hbranch

theorem ifLtR_false (a b t0 t1 t2 : Fin R) (c d : RMCmd R S)
    (x y : Fin R → ℕ)
    (h : ¬ x a < x b)
    (hab : a ≠ b) (hat0 : a ≠ t0) (hat1 : a ≠ t1) (hat2 : a ≠ t2) (hbt0 : b ≠ t0)
    (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (ht0t1 : t0 ≠ t1) (ht0t2 : t0 ≠ t2) (ht1t2 : t1 ≠ t2)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (hz2 : x t2 = 0)
    (ha : x a ≤ W) (hb : x b ≤ W)
    (hbranch : registerRun B W M d x y) :
    registerRun B W M (ifRegisterLt a b t0 t1 t2 c d) x y := by
  exact ifLeR_true b a t0 t1 t2 d c x y (by omega)
    (Ne.symm hab) hbt0 hbt1 hbt2 hat0 hat1 hat2 ht0t1 ht0t2 ht1t2 hz0 hz1 hz2 hb ha hbranch

theorem ifEqR_true (a b t0 t1 t2 : Fin R) (c d : RMCmd R S)
    (x y : Fin R → ℕ)
    (h : x a = x b)
    (hab : a ≠ b) (hat0 : a ≠ t0) (hat1 : a ≠ t1) (hat2 : a ≠ t2) (hbt0 : b ≠ t0)
    (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (ht0t1 : t0 ≠ t1) (ht0t2 : t0 ≠ t2) (ht1t2 : t1 ≠ t2)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (hz2 : x t2 = 0)
    (ha : x a ≤ W) (hb : x b ≤ W)
    (hbranch : registerRun B W M c x y) :
    registerRun B W M (ifRegisterEq a b t0 t1 t2 c d) x y := by
  have hinner := ifLeR_true b a t0 t1 t2 c d x y (by omega)
    (Ne.symm hab) hbt0 hbt1 hbt2 hat0 hat1 hat2 ht0t1 ht0t2 ht1t2 hz0 hz1 hz2 hb ha hbranch
  exact ifLeR_true a b t0 t1 t2 (ifRegisterLe b a t0 t1 t2 c d) d x y (by omega)
    hab hat0 hat1 hat2 hbt0 hbt1 hbt2 ht0t1 ht0t2 ht1t2 hz0 hz1 hz2 ha hb hinner

theorem ifEqR_false (a b t0 t1 t2 : Fin R) (c d : RMCmd R S)
    (x y : Fin R → ℕ)
    (h : ¬ x a = x b)
    (hab : a ≠ b) (hat0 : a ≠ t0) (hat1 : a ≠ t1) (hat2 : a ≠ t2) (hbt0 : b ≠ t0)
    (hbt1 : b ≠ t1) (hbt2 : b ≠ t2) (ht0t1 : t0 ≠ t1) (ht0t2 : t0 ≠ t2) (ht1t2 : t1 ≠ t2)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (hz2 : x t2 = 0)
    (ha : x a ≤ W) (hb : x b ≤ W)
    (hbranch : registerRun B W M d x y) :
    registerRun B W M (ifRegisterEq a b t0 t1 t2 c d) x y := by
  by_cases hle : x a ≤ x b
  · have hinner := ifLeR_false b a t0 t1 t2 c d x y (by omega)
      (Ne.symm hab) hbt0 hbt1 hbt2 hat0 hat1 hat2 ht0t1 ht0t2 ht1t2 hz0 hz1 hz2 hb ha hbranch
    exact ifLeR_true a b t0 t1 t2 (ifRegisterLe b a t0 t1 t2 c d) d x y hle
      hab hat0 hat1 hat2 hbt0 hbt1 hbt2 ht0t1 ht0t2 ht1t2 hz0 hz1 hz2 ha hb hinner
  · exact ifLeR_false a b t0 t1 t2 (ifRegisterLe b a t0 t1 t2 c d) d x y hle
      hab hat0 hat1 hat2 hbt0 hbt1 hbt2 ht0t1 ht0t2 ht1t2 hz0 hz1 hz2 ha hb hbranch

def cmpCScan (t : Fin R) (l e g : RMCmd R S) : ℕ → RMCmd R S
  | 0 => .ifZ t e (.seq (clearRegister t) g)
  | n + 1 => .ifZ t l (.seq (.dec t) (cmpCScan t l e g n))

theorem cmpCScan_run (t : Fin R) (l e g : RMCmd R S) (n : ℕ)
    (x y : Fin R → ℕ)
    (h : registerRun B W M (if x t < n then l else if x t = n then e else g)
      (upd x t 0) y) :
    registerRun B W M (cmpCScan t l e g n) x y := by
  induction n generalizing x with
  | zero =>
    by_cases hz : x t = 0
    · have he : registerRun B W M e x y := by
        simpa [hz, upd_zero_of x t hz] using h
      exact registerRun.ifZ_z hz he
    · have hg : registerRun B W M g (upd x t 0) y := by simpa [hz] using h
      exact registerRun.ifZ_nz (by omega) (registerRun.seq (clrR_run t x) hg)
  | succ n ih =>
    by_cases hz : x t = 0
    · have hl : registerRun B W M l x y := by
        simpa [hz, upd_zero_of x t hz] using h
      exact registerRun.ifZ_z hz hl
    · let z := upd x t (x t - 1)
      have hzt : z t = x t - 1 := by updsimp [z]
      have hlt : z t < n ↔ x t < n + 1 := by omega
      have heq : z t = n ↔ x t = n + 1 := by omega
      have he : upd z t 0 = upd x t 0 := by
        funext j
        updsimp [z]
      have h' : registerRun B W M
          (if z t < n then l else if z t = n then e else g) (upd z t 0) y := by
        simpa only [hlt, heq, he] using h
      exact registerRun.ifZ_nz (by omega) (registerRun.seq (registerRun.dec t x) (ih z h'))

def ifEqC (r : Fin R) (n : ℕ) (t0 t1 : Fin R) (c d : RMCmd R S) : RMCmd R S :=
  .seq (copyRegister r t0 t1) (cmpCScan t0 d c d n)

def ifLtC (r : Fin R) (n : ℕ) (t0 t1 : Fin R) (c d : RMCmd R S) : RMCmd R S :=
  .seq (copyRegister r t0 t1) (cmpCScan t0 c d d n)

theorem cmpC_run (r : Fin R) (n : ℕ) (t0 t1 : Fin R)
    (l e g : RMCmd R S) (x y : Fin R → ℕ)
    (hrt0 : r ≠ t0) (hrt1 : r ≠ t1) (ht0t1 : t0 ≠ t1)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (hr : x r ≤ W)
    (h : registerRun B W M (if x r < n then l else if x r = n then e else g) x y) :
    registerRun B W M (.seq (copyRegister r t0 t1) (cmpCScan t0 l e g n)) x y := by
  let z := upd x t0 (x r)
  have hcopy : registerRun B W M (copyRegister r t0 t1 : RMCmd R S) x z :=
    copyR_run r t0 t1 x hrt0 hrt1 ht0t1 hz1 hr
  have he : upd z t0 0 = x := by
    funext j
    updsimp [z]
  have hv : z t0 = x r := by updsimp [z]
  have h' : registerRun B W M
      (if z t0 < n then l else if z t0 = n then e else g) (upd z t0 0) y := by
    simpa only [he, hv] using h
  exact registerRun.seq hcopy (cmpCScan_run t0 l e g n z y h')

theorem ifEqC_true (r : Fin R) (n : ℕ) (t0 t1 : Fin R)
    (c d : RMCmd R S) (x y : Fin R → ℕ) (h : x r = n)
    (hrt0 : r ≠ t0) (hrt1 : r ≠ t1) (ht0t1 : t0 ≠ t1)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (hr : x r ≤ W) (_hn : n ≤ W)
    (hbranch : registerRun B W M c x y) :
    registerRun B W M (ifEqC r n t0 t1 c d) x y := by
  apply cmpC_run r n t0 t1 d c d x y
    hrt0 hrt1 ht0t1 hz0 hz1 hr ?_
  simpa [h] using hbranch

theorem ifEqC_false (r : Fin R) (n : ℕ) (t0 t1 : Fin R)
    (c d : RMCmd R S) (x y : Fin R → ℕ) (h : ¬ x r = n)
    (hrt0 : r ≠ t0) (hrt1 : r ≠ t1) (ht0t1 : t0 ≠ t1)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (hr : x r ≤ W) (_hn : n ≤ W)
    (hbranch : registerRun B W M d x y) :
    registerRun B W M (ifEqC r n t0 t1 c d) x y := by
  apply cmpC_run r n t0 t1 d c d x y
    hrt0 hrt1 ht0t1 hz0 hz1 hr ?_
  by_cases hlt : x r < n <;> simpa [hlt, h] using hbranch

theorem ifLtC_true (r : Fin R) (n : ℕ) (t0 t1 : Fin R)
    (c d : RMCmd R S) (x y : Fin R → ℕ) (h : x r < n)
    (hrt0 : r ≠ t0) (hrt1 : r ≠ t1) (ht0t1 : t0 ≠ t1)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (hr : x r ≤ W) (_hn : n ≤ W)
    (hbranch : registerRun B W M c x y) :
    registerRun B W M (ifLtC r n t0 t1 c d) x y := by
  apply cmpC_run r n t0 t1 c d d x y
    hrt0 hrt1 ht0t1 hz0 hz1 hr ?_
  simpa [h] using hbranch

theorem ifLtC_false (r : Fin R) (n : ℕ) (t0 t1 : Fin R)
    (c d : RMCmd R S) (x y : Fin R → ℕ) (h : ¬ x r < n)
    (hrt0 : r ≠ t0) (hrt1 : r ≠ t1) (ht0t1 : t0 ≠ t1)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (hr : x r ≤ W) (_hn : n ≤ W)
    (hbranch : registerRun B W M d x y) :
    registerRun B W M (ifLtC r n t0 t1 c d) x y := by
  apply cmpC_run r n t0 t1 c d d x y
    hrt0 hrt1 ht0t1 hz0 hz1 hr ?_
  by_cases he : x r = n <;> simpa [h, he] using hbranch

def switchRegister (r t0 t1 : Fin R) (cs : ℕ → RMCmd R S) : ℕ → RMCmd R S
  | 0 => .skip
  | n + 1 => ifEqC r n t0 t1 (cs n) (switchRegister r t0 t1 cs n)

theorem switchR_aux (r t0 t1 : Fin R) (cs : ℕ → RMCmd R S)
    (n : ℕ) (x y : Fin R → ℕ)
    (hrt0 : r ≠ t0) (hrt1 : r ≠ t1) (ht0t1 : t0 ≠ t1)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) (hr : x r ≤ W) (hn : n ≤ W + 1)
    (h : registerRun B W M (if x r < n then cs (x r) else .skip) x y) :
    registerRun B W M (switchRegister r t0 t1 cs n) x y := by
  induction n with
  | zero => simpa [switchRegister] using h
  | succ n ih =>
    by_cases he : x r = n
    · have hb : x r < n + 1 := by omega
      have hc : registerRun B W M (cs n) x y := by simpa [hb, he] using h
      exact ifEqC_true r n t0 t1 (cs n) (switchRegister r t0 t1 cs n) x y he
        hrt0 hrt1 ht0t1 hz0 hz1 hr (by omega) hc
    · have hb : x r < n + 1 ↔ x r < n := by omega
      have h' : registerRun B W M (if x r < n then cs (x r) else .skip) x y := by
        simpa only [hb] using h
      exact ifEqC_false r n t0 t1 (cs n) (switchRegister r t0 t1 cs n) x y he
        hrt0 hrt1 ht0t1 hz0 hz1 hr (by omega) (ih (by omega) h')

theorem switchR_run (r t0 t1 : Fin R) (cs : ℕ → RMCmd R S)
    (n : ℕ) (x y : Fin R → ℕ)
    (hi : x r < n) (hn : n ≤ W + 1) (hr : x r ≤ W)
    (hrt0 : r ≠ t0) (hrt1 : r ≠ t1) (ht0t1 : t0 ≠ t1)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0)
    (hc : registerRun B W M (cs (x r)) x y) :
    registerRun B W M (switchRegister r t0 t1 cs n) x y := by
  apply switchR_aux r t0 t1 cs n x y hrt0 hrt1 ht0t1 hz0 hz1 hr hn
  simpa [hi] using hc

theorem switchR_oob (r t0 t1 : Fin R) (cs : ℕ → RMCmd R S)
    (n : ℕ) (x : Fin R → ℕ)
    (hi : n ≤ x r) (hn : n ≤ W + 1) (hr : x r ≤ W)
    (hrt0 : r ≠ t0) (hrt1 : r ≠ t1) (ht0t1 : t0 ≠ t1)
    (hz0 : x t0 = 0) (hz1 : x t1 = 0) :
    registerRun B W M (switchRegister r t0 t1 cs n) x x := by
  apply switchR_aux r t0 t1 cs n x x hrt0 hrt1 ht0t1 hz0 hz1 hr hn
  have h : ¬ x r < n := by omega
  simpa [h] using (registerRun.skip (B := B) (W := W) (M := M) (S := S) x)

end Agafonov.Holzer
