import Agafonov.Holzer.UnaryDiagCode
import Mathlib.Tactic.Ring

/-!
# Encoding a finite unary transition table

For Holzer's Theorem 17 the code consists of a state-count header, the final
bits, and one fixed-width row for each state and view.
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim

/-- The view index splits into its least significant trit and the
index of the remaining heads (Holzer, 2002, Theorem 17). -/
private theorem viewIdx_succ {k : ℕ} (v : Fin (k + 1) → Fin 3) :
    viewIdx v =
      (v 0).val + 3 * viewIdx (fun i : Fin k => v i.succ) := by
  simp only [viewIdx, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
    Fin.val_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

/-- Every integer below the number of k-head views is the index of
one view vector (Holzer, 2002, Theorem 17). -/
theorem viewIdx_surjective (k j : ℕ) (hj : j < 3 ^ k) :
    ∃ v : Fin k → Fin 3, viewIdx v = j := by
  induction k generalizing j with
  | zero =>
      have hj0 : j = 0 := by simp only [pow_zero] at hj; omega
      subst j
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      simp [viewIdx]
  | succ k ih =>
      have hlow : j % 3 < 3 := Nat.mod_lt j (by decide)
      have hquot : j / 3 < 3 ^ k := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).2
        simpa [pow_succ] using hj
      obtain ⟨tail, htail⟩ := ih (j / 3) hquot
      let v : Fin (k + 1) → Fin 3 := Fin.cases ⟨j % 3, hlow⟩ tail
      refine ⟨v, ?_⟩
      rw [viewIdx_succ]
      change j % 3 + 3 * viewIdx tail = j
      rw [htail, Nat.mod_add_div]

/-- The low one-bits in the displayed arithmetic progression have
exactly the prescribed length (Holzer, 2002, Theorem 17). -/
theorem ones_shifted (q y : ℕ) :
    ones (2 ^ q - 1 + 2 ^ (q + 1) * y) = q := by
  induction q with
  | zero =>
      simp [ones]
  | succ q ih =>
      let z := 2 ^ q - 1 + 2 ^ (q + 1) * y
      have hterm : 2 ^ (q + 2) * y = 2 * (2 ^ (q + 1) * y) := by
        rw [pow_succ]
        ring
      have hform :
          2 ^ (q + 1) - 1 + 2 ^ (q + 2) * y = 2 * z + 1 := by
        have h1 : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
        have hp : 0 < 2 ^ q := Nat.pow_pos (by decide)
        dsimp [z]
        rw [hterm]
        generalize 2 ^ (q + 1) * y = X
        omega
      rw [hform, ones]
      have hmod : (2 * z + 1) % 2 = 1 := by omega
      have hdiv : (2 * z + 1) / 2 = z := by omega
      rw [dif_pos hmod, hdiv, ih]

/-- Little-endian packing of n fields, each occupying w binary
positions. -/
def fieldPack (w n : ℕ) (g : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n + 1 => g 0 + 2 ^ w * fieldPack w n (fun j => g (j + 1))

/-- A packed sequence of bounded fields fits in its allocated bit
interval (Holzer, 2002, Theorem 17). -/
theorem fieldPack_lt (w n : ℕ) (g : ℕ → ℕ)
    (hg : ∀ j, j < n → g j < 2 ^ w) :
    fieldPack w n g < 2 ^ (n * w) := by
  induction n generalizing g with
  | zero =>
      simp [fieldPack]
  | succ n ih =>
      have hg0 : g 0 < 2 ^ w := hg 0 (by omega)
      have hgt : ∀ j, j < n → g (j + 1) < 2 ^ w := by
        intro j hj
        exact hg (j + 1) (by omega)
      have htail := ih (g := fun j => g (j + 1)) hgt
      change g 0 + 2 ^ w * fieldPack w n (fun j => g (j + 1)) <
        2 ^ ((n + 1) * w)
      have hinc :
          g 0 + 2 ^ w * fieldPack w n (fun j => g (j + 1)) <
            2 ^ w * (fieldPack w n (fun j => g (j + 1)) + 1) := by
        calc
          g 0 + 2 ^ w * fieldPack w n (fun j => g (j + 1)) <
              2 ^ w + 2 ^ w * fieldPack w n (fun j => g (j + 1)) :=
            Nat.add_lt_add_right hg0 _
          _ = 2 ^ w * (fieldPack w n (fun j => g (j + 1)) + 1) := by ring
      have htail' :
          fieldPack w n (fun j => g (j + 1)) + 1 ≤ 2 ^ (n * w) :=
        Nat.succ_le_of_lt htail
      have hmul := Nat.mul_le_mul_left (2 ^ w) htail'
      calc
        g 0 + 2 ^ w * fieldPack w n (fun j => g (j + 1)) <
            2 ^ w * (fieldPack w n (fun j => g (j + 1)) + 1) := hinc
        _ ≤ 2 ^ w * 2 ^ (n * w) := hmul
        _ = 2 ^ ((n + 1) * w) := by
          rw [Nat.succ_mul, pow_add]
          ring

/-- Extracting a field from a packed sequence recovers the original
field (Holzer, 2002, Theorem 17). -/
theorem fieldPack_extract (w n : ℕ) (g : ℕ → ℕ)
    (hg : ∀ j, j < n → g j < 2 ^ w)
    {j : ℕ} (hj : j < n) :
    fieldPack w n g / 2 ^ (j * w) % 2 ^ w = g j := by
  induction n generalizing j g with
  | zero =>
      omega
  | succ n ih =>
      cases j with
      | zero =>
          have hg0 : g 0 < 2 ^ w := hg 0 (by omega)
          simp [fieldPack, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hg0]
      | succ j =>
          have hg0 : g 0 < 2 ^ w := hg 0 (by omega)
          have hgt : ∀ l, l < n → g (l + 1) < 2 ^ w := by
            intro l hl
            exact hg (l + 1) (by omega)
          have hB : 0 < 2 ^ w := Nat.pow_pos (by decide)
          have hexp : (j + 1) * w = w + j * w := by ring
          change
            (g 0 + 2 ^ w * fieldPack w n (fun l => g (l + 1))) /
                2 ^ ((j + 1) * w) % 2 ^ w = g (j + 1)
          rw [hexp, pow_add, ← Nat.div_div_eq_div_mul]
          rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hg0]
          simp only [zero_add]
          exact ih (g := fun l => g (l + 1)) hgt (j := j) (by omega)

/-- Removing a low-order field before division leaves the quotient
of the high-order fields (Holzer, 2002, Theorem 17). -/
private theorem low_mul_div (a b x c : ℕ)
    (ha : a < b) (hb : 0 < b) :
    (a + b * x) / (b * c) = x / c := by
  rw [← Nat.div_div_eq_div_mul]
  rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt ha]
  simp

/-- Truncating to w bits before extracting a subfield does not change
that subfield when it lies inside the w-bit interval. -/
private theorem mod_div_mod (x w d l : ℕ) (hwidth : d + l ≤ w) :
    x / 2 ^ d % 2 ^ l = (x % 2 ^ w) / 2 ^ d % 2 ^ l := by
  have hdw : d ≤ w := by omega
  have hlw : l ≤ w - d := by omega
  have hexp : d + (w - d) = w := by omega
  have hexp' : l + (w - d - l) = w - d := by omega
  have hfac : 2 ^ w = 2 ^ d * 2 ^ (w - d) := by
    rw [← pow_add, hexp]
  have hfac' : 2 ^ (w - d) = 2 ^ l * 2 ^ (w - d - l) := by
    rw [← pow_add, hexp']
  have hdecomp : x % 2 ^ w + 2 ^ w * (x / 2 ^ w) = x :=
    Nat.mod_add_div x (2 ^ w)
  have hquot :
      x / 2 ^ d =
        (x % 2 ^ w) / 2 ^ d + 2 ^ (w - d) * (x / 2 ^ w) := by
    calc
      x / 2 ^ d =
          (x % 2 ^ w + 2 ^ w * (x / 2 ^ w)) / 2 ^ d := by rw [hdecomp]
      _ = (x % 2 ^ w + 2 ^ d *
          (2 ^ (w - d) * (x / 2 ^ w))) / 2 ^ d := by
            rw [hfac]
            congr 1
            ring
      _ = (x % 2 ^ w) / 2 ^ d + 2 ^ (w - d) * (x / 2 ^ w) :=
            Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))
  rw [hquot, hfac']
  calc
    ((x % 2 ^ w) / 2 ^ d +
        (2 ^ l * 2 ^ (w - d - l)) * (x / 2 ^ w)) % 2 ^ l =
        ((x % 2 ^ w) / 2 ^ d +
          2 ^ l * (2 ^ (w - d - l) * (x / 2 ^ w))) % 2 ^ l := by
            congr 1
            ring
    _ = (x % 2 ^ w) / 2 ^ d % 2 ^ l := by
          rw [Nat.add_mul_mod_self_left]

/-- Extracting a subfield after a fixed offset from a packed block. -/
private theorem shifted_field_extract (x P w d l r : ℕ)
    (hblock : x / 2 ^ P % 2 ^ w = r)
    (hwidth : d + l ≤ w) :
    x / 2 ^ (P + d) % 2 ^ l = r / 2 ^ d % 2 ^ l := by
  rw [pow_add, ← Nat.div_div_eq_div_mul]
  rw [mod_div_mod _ _ _ _ hwidth, hblock]

/-- The move fields inside one row are themselves a base-four packed
sequence. -/
def movePack {k : ℕ} (m : Fin k → Fin 3) : ℕ :=
  fieldPack 2 k
    (fun j => if hj : j < k then (m ⟨j, hj⟩).val else 0)

/-- A move sequence fits in its 2k allocated row bits. -/
theorem movePack_lt {k : ℕ} (m : Fin k → Fin 3) :
    movePack m < 2 ^ (2 * k) := by
  have hg : ∀ j, j < k →
      (if hj : j < k then (m ⟨j, hj⟩).val else 0) < 2 ^ 2 := by
    intro j hj
    simp [hj]
    have hm := (m ⟨j, hj⟩).isLt
    omega
  have h := fieldPack_lt 2 k
    (fun j => if hj : j < k then (m ⟨j, hj⟩).val else 0) hg
  have hpow : 2 ^ (k * 2) = 2 ^ (2 * k) := by
    congr 1
    omega
  change fieldPack 2 k
      (fun j => if hj : j < k then (m ⟨j, hj⟩).val else 0) <
      2 ^ (k * 2) at h
  rw [hpow] at h
  exact h

/-- The i-th base-four digit of the move packing is the i-th move. -/
private theorem movePack_extract {k : ℕ} (m : Fin k → Fin 3)
    (i : Fin k) :
    movePack m / 4 ^ i.val % 4 = (m i).val := by
  have hg : ∀ j, j < k →
      (if hj : j < k then (m ⟨j, hj⟩).val else 0) < 2 ^ 2 := by
    intro j hj
    simp [hj]
    have hm := (m ⟨j, hj⟩).isLt
    omega
  have hpack := fieldPack_extract 2 k
    (fun j => if hj : j < k then (m ⟨j, hj⟩).val else 0) hg i.isLt
  have hpow : 2 ^ (i.val * 2) = 4 ^ i.val := by
    rw [Nat.mul_comm, pow_mul]
    norm_num
  have hval :
      (if hi : i.val < k then (m ⟨i.val, hi⟩).val else 0) = (m i).val := by
    simp
  change fieldPack 2 k
      (fun j => if hj : j < k then (m ⟨j, hj⟩).val else 0) /
        2 ^ (i.val * 2) % 2 ^ 2 =
      (if hi : i.val < k then (m ⟨i.val, hi⟩).val else 0) at hpack
  rw [hpow, hval] at hpack
  exact hpack

/-- A destination field and its movement fields fit in a row of the
width fixed by the diagonal code. -/
def rowEntry {k : ℕ} (t : Sim.Tab k) (s : ℕ)
    (v : Fin k → Fin 3) : ℕ :=
  match t.act s v with
  | none => 0
  | some (s', m) => 1 + 2 * s' + 2 ^ (t.q + 1) * movePack m

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hp : 0 < 2 ^ n := Nat.pow_pos (by decide)
      rw [pow_succ]
      omega

private theorem destination_low_bound (q s : ℕ)
    (_hq : 0 < q) (hs : s < q) :
    1 + 2 * s < 2 ^ (q + 1) := by
  have hpow := nat_le_two_pow q
  have hs' : s < 2 ^ q := lt_of_lt_of_le hs hpow
  have hsle : s ≤ 2 ^ q - 1 := Nat.le_pred_of_lt hs'
  rw [pow_succ]
  omega

/-- Every row entry is strictly smaller than its allocated row width. -/
theorem rowEntry_lt {k : ℕ} (t : Sim.Tab k)
    (ht : TabOk t) {s : ℕ} (_hs : s < t.q) (v : Fin k → Fin 3) :
    rowEntry t s v < 2 ^ rowW k t.q := by
  cases hact : t.act s v with
  | none =>
      rw [show rowEntry t s v = 0 by simp only [rowEntry, hact]]
      exact Nat.pow_pos (by decide)
  | some a =>
      rcases a with ⟨s', m⟩
      have hs' := ht.2.1 s v s' m hact
      have hdest := destination_low_bound t.q s' ht.1 hs'
      have hmove := movePack_lt m
      have hmove' : movePack m + 1 ≤ 2 ^ (2 * k) :=
        Nat.succ_le_of_lt hmove
      have hsum :
          1 + 2 * s' + 2 ^ (t.q + 1) * movePack m <
            2 ^ (t.q + 1) * (movePack m + 1) := by
        calc
          1 + 2 * s' + 2 ^ (t.q + 1) * movePack m <
              2 ^ (t.q + 1) + 2 ^ (t.q + 1) * movePack m :=
            Nat.add_lt_add_right hdest _
          _ = 2 ^ (t.q + 1) * (movePack m + 1) := by ring
      have hmul := Nat.mul_le_mul_left (2 ^ (t.q + 1)) hmove'
      have hpow :
          2 ^ (t.q + 1) * 2 ^ (2 * k) = 2 ^ rowW k t.q := by
        rw [← pow_add, rowW]
        congr 1
        omega
      rw [show rowEntry t s v = 1 + 2 * s' + 2 ^ (t.q + 1) * movePack m by
        simp only [rowEntry, hact]]
      exact lt_of_lt_of_le hsum (le_trans hmul (le_of_eq hpow))

/-- Choose the unique view vector with a given base-three index. -/
private noncomputable def viewAt (k j : ℕ) (hj : j < 3 ^ k) :
    Fin k → Fin 3 :=
  Classical.choose (viewIdx_surjective k j hj)

/-- The chosen view has the requested index. -/
private theorem viewAt_spec (k j : ℕ) (hj : j < 3 ^ k) :
    viewIdx (viewAt k j hj) = j :=
  Classical.choose_spec (viewIdx_surjective k j hj)

/-- The row value at a linear row number, with unused rows set to zero. -/
noncomputable def rowAt {k : ℕ} (t : Sim.Tab k) (j : ℕ) : ℕ :=
  if hj : j < t.q * 3 ^ k then
    rowEntry t (j / 3 ^ k)
      (viewAt k (j % 3 ^ k) (Nat.mod_lt j (Nat.pow_pos (by decide))))
  else 0

/-- Valid row numbers decode to a state and a unique view index. -/
theorem rowAt_lt {k : ℕ} (t : Sim.Tab k)
    (ht : TabOk t) {j : ℕ} (hj : j < t.q * 3 ^ k) :
    rowAt t j < 2 ^ rowW k t.q := by
  have hA : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have hs : j / 3 ^ k < t.q :=
    (Nat.div_lt_iff_lt_mul hA).2 hj
  unfold rowAt
  rw [dif_pos hj]
  exact rowEntry_lt t ht hs _

/-- The row index assigned to (state, view) decodes back to that
same state and view (Holzer, 2002, Theorem 17). -/
theorem rowAt_index {k : ℕ} (t : Sim.Tab k)
    {s : ℕ} (hs : s < t.q) (v : Fin k → Fin 3) :
    rowAt t (s * 3 ^ k + viewIdx v) = rowEntry t s v := by
  have hA : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have hvi : viewIdx v < 3 ^ k := viewIdx_lt k v
  have hj : s * 3 ^ k + viewIdx v < t.q * 3 ^ k := by
    have hsle : s + 1 ≤ t.q := Nat.succ_le_of_lt hs
    have hmul := Nat.mul_le_mul_right (3 ^ k) hsle
    calc
      s * 3 ^ k + viewIdx v < s * 3 ^ k + 3 ^ k :=
        Nat.add_lt_add_left hvi _
      _ = (s + 1) * 3 ^ k := by ring
      _ ≤ t.q * 3 ^ k := hmul
  have hdiv :
      (s * 3 ^ k + viewIdx v) / 3 ^ k = s := by
    rw [show s * 3 ^ k + viewIdx v =
      viewIdx v + 3 ^ k * s by ring]
    rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt hvi]
    simp
  have hmod :
      (s * 3 ^ k + viewIdx v) % 3 ^ k = viewIdx v := by
    rw [show s * 3 ^ k + viewIdx v =
      3 ^ k * s + viewIdx v by ring]
    rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hvi]
  have hview :
      viewAt k ((s * 3 ^ k + viewIdx v) % 3 ^ k)
        (Nat.mod_lt _ hA) = v := by
    apply viewIdx_inj k
    rw [viewAt_spec, hmod]
  simp [rowAt, hj, hdiv, hview]

/-- All rows together form a bounded sequence of disjoint row fields. -/
noncomputable def rowPack {k : ℕ} (t : Sim.Tab k) : ℕ :=
  fieldPack (rowW k t.q) (t.q * 3 ^ k) (rowAt t)

/-- The complete row packing fits above the fixed header interval. -/
private theorem rowPack_lt {k : ℕ} (t : Sim.Tab k)
    (ht : TabOk t) :
    rowPack t < 2 ^ (t.q * 3 ^ k * rowW k t.q) := by
  apply fieldPack_lt
  intro j hj
  exact rowAt_lt t ht hj

/-- Extracting a packed row gives the row value assigned to its index. -/
private theorem rowPack_extract {k : ℕ} (t : Sim.Tab k)
    (ht : TabOk t) {j : ℕ} (hj : j < t.q * 3 ^ k) :
    rowPack t / 2 ^ (j * rowW k t.q) %
      2 ^ rowW k t.q = rowAt t j := by
  exact fieldPack_extract (rowW k t.q) (t.q * 3 ^ k)
    (rowAt t) (fun l hl => rowAt_lt t ht hl) hj

/-- Row numbers of valid states and views stay below the row count. -/
private theorem index_lt {k q s : ℕ} (hs : s < q) (v : Fin k → Fin 3) :
    s * 3 ^ k + viewIdx v < q * 3 ^ k := by
  have hvi : viewIdx v < 3 ^ k := viewIdx_lt k v
  have hsle : s + 1 ≤ q := Nat.succ_le_of_lt hs
  have hmul := Nat.mul_le_mul_right (3 ^ k) hsle
  calc s * 3 ^ k + viewIdx v < s * 3 ^ k + 3 ^ k := Nat.add_lt_add_left hvi _
    _ = (s + 1) * 3 ^ k := by ring
    _ ≤ q * 3 ^ k := hmul

/-- The packed final bits. -/
def finPack {k : ℕ} (t : Sim.Tab k) : ℕ :=
  fieldPack 1 t.q (fun s => if t.fin s = true then 1 else 0)

private theorem finPack_lt {k : ℕ} (t : Sim.Tab k) : finPack t < 2 ^ t.q := by
  have h := fieldPack_lt 1 t.q (fun s => if t.fin s = true then 1 else 0)
    (fun j _ => by split <;> norm_num)
  simpa [finPack] using h

private theorem finPack_extract {k : ℕ} (t : Sim.Tab k) {s : ℕ} (hs : s < t.q) :
    finPack t / 2 ^ s % 2 = if t.fin s = true then 1 else 0 := by
  have h := fieldPack_extract 1 t.q (fun s => if t.fin s = true then 1 else 0)
    (fun j _ => by split <;> norm_num) hs
  simpa [finPack] using h

/-- The numeric code of a table: header, final bits and rows. -/
noncomputable def codeNum {k : ℕ} (t : Sim.Tab k) : ℕ :=
  1 + 2 * (2 ^ t.q - 1 + 2 ^ (t.q + 1) * (finPack t + 2 ^ t.q * rowPack t))

private theorem code_form (A Y : ℕ) (hA : 1 ≤ A) :
    1 + 2 * (A - 1 + 2 * A * Y) = (2 * A - 1) + 4 * A * Y := by
  obtain ⟨B, rfl⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
  have h1 : B + 1 - 1 = B := by omega
  have h2 : 2 * (B + 1) - 1 = 2 * B + 1 := by omega
  rw [h1, h2]
  ring

theorem codeNum_split {k : ℕ} (t : Sim.Tab k) :
    codeNum t = (2 ^ (t.q + 1) - 1) +
      2 ^ (t.q + 2) * (finPack t + 2 ^ t.q * rowPack t) := by
  have hA : 1 ≤ 2 ^ t.q := Nat.one_le_two_pow
  have e1 : 2 ^ (t.q + 1) = 2 * 2 ^ t.q := by ring
  have e2 : 2 ^ (t.q + 2) = 4 * 2 ^ t.q := by ring
  unfold codeNum
  rw [e2, e1]
  exact code_form _ _ hA

private theorem codeNum_div_head {k : ℕ} (t : Sim.Tab k) :
    codeNum t / 2 ^ (t.q + 2) = finPack t + 2 ^ t.q * rowPack t := by
  rw [codeNum_split]
  have hpos : 0 < 2 ^ (t.q + 2) := Nat.pow_pos (by decide)
  rw [Nat.add_mul_div_left _ _ hpos]
  have hlt : 2 ^ (t.q + 1) - 1 < 2 ^ (t.q + 2) := by
    have h1 : 2 ^ (t.q + 2) = 2 * 2 ^ (t.q + 1) := by ring
    have h2 : 0 < 2 ^ (t.q + 1) := Nat.pow_pos (by decide)
    omega
  rw [Nat.div_eq_of_lt hlt]
  simp

private theorem codeQ_codeNum {k : ℕ} (t : Sim.Tab k) : codeQ (codeNum t) = t.q := by
  have h : codeNum t / 2 =
      2 ^ t.q - 1 + 2 ^ (t.q + 1) * (finPack t + 2 ^ t.q * rowPack t) := by
    unfold codeNum
    omega
  unfold codeQ
  rw [h]
  exact ones_shifted _ _

private theorem codeNum_Y_mod {k : ℕ} (t : Sim.Tab k) {j l : ℕ} (h : j + l ≤ t.q) :
    (finPack t + 2 ^ t.q * rowPack t) / 2 ^ j % 2 ^ l = finPack t / 2 ^ j % 2 ^ l := by
  rw [mod_div_mod (finPack t + 2 ^ t.q * rowPack t) t.q j l h]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (finPack_lt t)]

private theorem codeNum_finbit {k : ℕ} (t : Sim.Tab k) {s : ℕ} (hs : s < t.q) :
    bitN (codeNum t) (t.q + 2 + s) = if t.fin s = true then 1 else 0 := by
  unfold bitN
  rw [pow_add (2 : ℕ) (t.q + 2) s, ← Nat.div_div_eq_div_mul, codeNum_div_head]
  have h1 := codeNum_Y_mod t (j := s) (l := 1) (by omega)
  rw [pow_one] at h1
  rw [h1]
  exact finPack_extract t hs

private theorem codeNum_div_rows {k : ℕ} (t : Sim.Tab k) :
    codeNum t / 2 ^ (t.q + 2 + t.q) = rowPack t := by
  rw [pow_add (2 : ℕ) (t.q + 2) t.q, ← Nat.div_div_eq_div_mul, codeNum_div_head]
  have hpos : 0 < 2 ^ t.q := Nat.pow_pos (by decide)
  rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (finPack_lt t)]
  simp

private theorem codeNum_block {k : ℕ} (t : Sim.Tab k) (ht : TabOk t) {s : ℕ}
    (hs : s < t.q) (v : Fin k → Fin 3) :
    codeNum t / 2 ^ rowPos k t.q s (viewIdx v) % 2 ^ rowW k t.q = rowEntry t s v := by
  have hj := index_lt hs v
  unfold rowPos
  rw [pow_add (2 : ℕ) (t.q + 2 + t.q), ← Nat.div_div_eq_div_mul, codeNum_div_rows]
  rw [rowPack_extract t ht hj, rowAt_index t hs v]

private theorem codeAct_codeNum {k : ℕ} (t : Sim.Tab k) (ht : TabOk t) (s : ℕ)
    (v : Fin k → Fin 3) : codeAct k (codeNum t) s v = t.act s v := by
  by_cases hs : s < t.q
  · have hblock := codeNum_block t ht hs v
    simp only [codeAct, codeQ_codeNum]
    set pos := rowPos k t.q s (viewIdx v) with hpos
    cases hact : t.act s v with
    | none =>
        have hr : rowEntry t s v = 0 := by simp only [rowEntry, hact]
        have hbit : bitN (codeNum t) pos = 0 := by
          have h := shifted_field_extract (codeNum t) pos (rowW k t.q) 0 1
            (rowEntry t s v) hblock (by unfold rowW; omega)
          unfold bitN
          simpa [hr] using h
        have hn : ¬ (s < t.q ∧ bitN (codeNum t) pos = 1) := fun h => by
          have h2 := h.2
          rw [hbit] at h2
          omega
        rw [if_neg hn]
    | some a =>
        obtain ⟨s', m⟩ := a
        have hs' : s' < t.q := ht.2.1 s v s' m hact
        have hr : rowEntry t s v = 1 + 2 * s' + 2 ^ (t.q + 1) * movePack m := by
          simp only [rowEntry, hact]
        have hlow := destination_low_bound t.q s' ht.1 hs'
        have hev : 2 ^ (t.q + 1) * movePack m = 2 * (2 ^ t.q * movePack m) := by ring
        have hbit : bitN (codeNum t) pos = 1 := by
          have h := shifted_field_extract (codeNum t) pos (rowW k t.q) 0 1
            (rowEntry t s v) hblock (by unfold rowW; omega)
          unfold bitN
          simp only [add_zero, pow_zero, Nat.div_one, pow_one] at h
          rw [h, hr, hev]
          omega
        have hdest : codeNum t / 2 ^ (pos + 1) % 2 ^ t.q % t.q = s' := by
          have h := shifted_field_extract (codeNum t) pos (rowW k t.q) 1 t.q
            (rowEntry t s v) hblock (by unfold rowW; omega)
          rw [h, hr]
          have e : (1 + 2 * s' + 2 ^ (t.q + 1) * movePack m) / 2 ^ 1 =
              s' + 2 ^ t.q * movePack m := by
            rw [hev]
            omega
          rw [e, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (lt_of_lt_of_le hs' (nat_le_two_pow _)),
            Nat.mod_eq_of_lt hs']
        have hmove : ∀ i : Fin k,
            codeNum t / 2 ^ (pos + 1 + t.q + 2 * i.val) % 4 % 3 = (m i).val := by
          intro i
          have hw : 1 + t.q + 2 * i.val + 2 ≤ rowW k t.q := by
            unfold rowW
            have := i.isLt
            omega
          have h := shifted_field_extract (codeNum t) pos (rowW k t.q)
            (1 + t.q + 2 * i.val) 2 (rowEntry t s v) hblock hw
          rw [show pos + 1 + t.q + 2 * i.val = pos + (1 + t.q + 2 * i.val) by ring,
            show (4 : ℕ) = 2 ^ 2 by norm_num, h, hr]
          have hp : 2 ^ (1 + t.q + 2 * i.val) = 2 ^ (t.q + 1) * 4 ^ i.val := by
            rw [show 1 + t.q + 2 * i.val = (t.q + 1) + 2 * i.val by ring, pow_add, pow_mul]
            norm_num
          have e : (1 + 2 * s' + 2 ^ (t.q + 1) * movePack m) / 2 ^ (1 + t.q + 2 * i.val) =
              movePack m / 4 ^ i.val := by
            rw [hp]
            exact low_mul_div _ _ _ _ hlow (Nat.pow_pos (by decide))
          rw [e, show (2 : ℕ) ^ 2 = 4 by norm_num, movePack_extract m i]
          exact Nat.mod_eq_of_lt (m i).isLt
        have hcond : s < t.q ∧ bitN (codeNum t) pos = 1 := ⟨hs, hbit⟩
        rw [if_pos hcond, hdest]
        exact congrArg some (Prod.ext rfl (funext fun i => Fin.ext (hmove i)))
  · have hn : ¬ (s < t.q ∧ bitN (codeNum t) (rowPos k t.q s (viewIdx v)) = 1) :=
      fun h => hs h.1
    simp only [codeAct, codeQ_codeNum]
    rw [if_neg hn]
    exact (ht.2.2 s (not_lt.mp hs) v).symm

/-- Number of binary places reserved for the header, final bits and rows. -/
def codeBits (k q : ℕ) : ℕ := (q + 2) + (q + q * 3 ^ k * rowW k q)

private theorem pack_pair_lt {a A b C : ℕ} (ha : a < A) (hb : b < C) :
    a + A * b < A * C := by
  calc a + A * b < A + A * b := Nat.add_lt_add_right ha _
       _ = A * (b + 1) := by rw [Nat.mul_succ, Nat.add_comm]
       _ ≤ A * C := Nat.mul_le_mul_left _ hb

/-- The concrete packed table fits in the prescribed number of bits. -/
theorem codeNum_lt {k : ℕ} (t : Sim.Tab k) (ht : TabOk t) :
    codeNum t < 2 ^ codeBits k t.q := by
  have head : 2 ^ (t.q + 1) - 1 < 2 ^ (t.q + 2) := by
    have h := Nat.two_pow_pos (t.q + 1)
    calc 2 ^ (t.q + 1) - 1 < 2 ^ (t.q + 1) := by omega
         _ ≤ 2 ^ (t.q + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [codeNum_split]
  simpa only [codeBits, pow_add] using
    pack_pair_lt head (pack_pair_lt (finPack_lt t) (rowPack_lt t ht))

/-- The concrete packed table decodes to the given admissible table. -/
theorem codeNum_spec {k : ℕ} (t : Sim.Tab k) (ht : TabOk t) :
    Odd (codeNum t) ∧ codeQ (codeNum t) = t.q ∧
      (∀ s v, codeAct k (codeNum t) s v = t.act s v) ∧
      ∀ s, s < t.q → t.fin s = (codeTab k (codeNum t)).fin s := by
  refine ⟨⟨2 ^ t.q - 1 + 2 ^ (t.q + 1) * (finPack t + 2 ^ t.q * rowPack t),
    by unfold codeNum; ring⟩, codeQ_codeNum t, codeAct_codeNum t ht, ?_⟩
  intro s hs
  have hb := codeNum_finbit t hs
  simp only [codeTab, codeQ_codeNum]
  rw [hb]
  cases h : t.fin s <;> simp [hs]

/-- Every admissible table has an odd code within its reserved bit length (Holzer, 2002, Theorem 17). -/
theorem exists_code_lt (k : ℕ) (t : Sim.Tab k) (ht : TabOk t) :
    ∃ e : ℕ, e < 2 ^ codeBits k t.q ∧ Odd e ∧ codeQ e = t.q ∧ (∀ s v, codeAct k e s v = t.act s v) ∧
      ∀ s, s < t.q → t.fin s = (codeTab k e).fin s := by
  exact ⟨codeNum t, codeNum_lt t ht, codeNum_spec t ht⟩

/-- Every admissible table has an odd code (Holzer, 2002, Theorem 17). -/
theorem exists_code (k : ℕ) (t : Sim.Tab k) (ht : TabOk t) :
    ∃ e : ℕ, Odd e ∧ codeQ e = t.q ∧ (∀ s v, codeAct k e s v = t.act s v) ∧
      ∀ s, s < t.q → t.fin s = (codeTab k e).fin s := by
  obtain ⟨e, _, he⟩ := exists_code_lt k t ht
  exact ⟨e, he⟩

#print axioms viewIdx_surjective
#print axioms ones_shifted
#print axioms fieldPack_lt
#print axioms fieldPack_extract
#print axioms movePack_lt
#print axioms rowEntry_lt
#print axioms rowAt_lt
#print axioms rowAt_index
#print axioms codeNum_split
#print axioms codeNum_lt
#print axioms codeNum_spec
#print axioms exists_code_lt
#print axioms exists_code

end Agafonov.Holzer.Diag
