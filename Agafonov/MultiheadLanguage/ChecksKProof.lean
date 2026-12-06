module
public import Agafonov.MultiheadLanguage.ChecksK
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs
@[expose] public section

/-!
# The cell equations for the witness language

This file proves the arithmetic and list-theoretic characterization of Definition 5 in
Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent multi-head automata*,
Journal of Computer and System Sciences 114 (2020).

The proof identifies the scale operation with uniform repetition whenever the target length
is an integer multiple of the source length. It then translates each track equation in
Definition 5 into, and out of, the corresponding equation between cells.
-/

namespace Agafonov.MultiheadLanguage

/-- The binomial counts in the definition differ by exactly the number of ordinary pairs. -/
private theorem pairCount_eq_midCount_add (K : ℕ) (hK : 3 ≤ K) :
    pairCount K = midCount K + (K - 2) := by
  unfold pairCount midCount
  have hsub : K - 1 = (K - 2) + 1 := by omega
  have h2 := Nat.choose_succ_succ' (K - 2) 1
  simp only [Nat.reduceAdd, Nat.choose_one_right] at h2
  rw [hsub, h2]
  omega

/-- Every triangular offset used by a scaled pair is at most the number of middle pairs. -/
private theorem triangular_le_midCount (K i : ℕ) (hiK : i + 3 ≤ K) :
    i * (i - 1) / 2 ≤ midCount K := by
  have hi : i ≤ K - 2 := by omega
  calc
    i * (i - 1) / 2 = i.choose 2 := by
      rw [← Nat.choose_two_right]
    _ ≤ (K - 2).choose 2 := Nat.choose_le_choose 2 hi
    _ ≤ midCount K := by
      unfold midCount
      omega

/-- The natural subtraction in a scaled length is positive. -/
private theorem scaled_block_positive (K i : ℕ) (hiK : i + 3 ≤ K) :
    0 < 2 * midCount K - i * (i - 1) / 2 := by
  have ht : i * (i - 1) / 2 ≤ midCount K :=
    triangular_le_midCount K i hiK
  have hm : 1 ≤ midCount K := by
    unfold midCount
    omega
  omega

/-- The length assigned to a scaled pair is twice the source length times its repetition
count. -/
private theorem scaled_block_count (K n i : ℕ) (hiK : i + 3 ≤ K) :
    4 * n * midCount K - n * (i * (i - 1)) =
      2 * n * (2 * midCount K - i * (i - 1) / 2) := by
  let m := midCount K
  let t := i * (i - 1) / 2
  have ht : 2 * t = i * (i - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self i)
  have htm : t ≤ m := by
    simpa [t, m] using triangular_le_midCount K i hiK
  change 4 * n * m - n * (i * (i - 1)) = 2 * n * (2 * m - t)
  calc
    4 * n * m - n * (i * (i - 1)) = 4 * n * m - n * (2 * t) := by
      rw [← ht]
    _ = (2 * n) * (2 * m) - (2 * n) * t := by
      congr 1 <;> ring
    _ = 2 * n * (2 * m - t) := by
      rw [Nat.mul_sub_left_distrib]

/-- The two intervals in a scaled pair meet at the common tail boundary. -/
private theorem scaled_end_eq_tail (n m t : ℕ) (ht : t ≤ m) :
    2 * n * (1 + t) + 2 * n * (2 * m - t) = 2 * n * (2 * m + 1) := by
  have hsum : (1 + t) + (2 * m - t) = 2 * m + 1 := by omega
  rw [← Nat.mul_add, hsum]

/-- The right endpoint of one ordinary block. -/
private theorem blockSlice_lt (B j q : ℕ) (hq : q < B) :
    B * j + q < B * (j + 1) := by
  calc
    B * j + q < B * j + B := Nat.add_lt_add_left hq (B * j)
    _ = B * (j + 1) := by rw [Nat.mul_succ]

/-- A finite track segment, read from consecutive cells of a word. -/
private def trackSlice {K : ℕ} (w : List (SigmaK K)) (start track len : ℕ) :
    List (Fin 3) :=
  List.ofFn (fun q : Fin len => trackAt w (start + q.val) track)

/-- Reading a finite track segment preserves its prescribed length. -/
private theorem trackSlice_length {K : ℕ} (w : List (SigmaK K))
    (start track len : ℕ) :
    (trackSlice w start track len).length = len := by
  simp [trackSlice]

/-- The defaulted lookup of a finite track segment is its cell lookup in range. -/
private theorem trackSlice_getD {K : ℕ} (w : List (SigmaK K))
    (start track len q : ℕ) :
    (trackSlice w start track len).getD q 2 =
      if q < len then trackAt w (start + q) track else 2 := by
  by_cases hq : q < len <;> simp [trackSlice, List.getD_eq_getElem?_getD, hq]

/-- In-range lookup in a finite track segment. -/
private theorem trackSlice_getD_lt {K : ℕ} (w : List (SigmaK K))
    (start track len q : ℕ) (hq : q < len) :
    (trackSlice w start track len).getD q 2 = trackAt w (start + q) track := by
  rw [trackSlice_getD, ite_eq_left hq]

/-- In-range trackAt is the track of the corresponding list cell. -/
private theorem trackAt_eq_track {K : ℕ} {w : List (SigmaK K)}
    {p : ℕ} (hp : p < w.length) (i : ℕ) :
    trackAt w p i = track w[p] i := by
  simp [trackAt, hp]

/-- Equality of finite lists follows from equality of all their defaulted lookups in range. -/
private theorem list_ext_getD {α : Type} (d : α) {u v : List α}
    (hlen : u.length = v.length)
    (hget : ∀ p, p < u.length → u.getD p d = v.getD p d) : u = v := by
  apply List.ext_getElem hlen
  intro p hpU hpV
  rw [List.getElem_eq_getD d, List.getElem_eq_getD d]
  exact hget p hpU

/-- Defaulted lookup of an append splits at the length of its first list. -/
private theorem getD_append {α : Type} (u v : List α) (p : ℕ) (d : α) :
    (u ++ v).getD p d =
      if p < u.length then u.getD p d else v.getD (p - u.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs <;> rfl

/-- Repeating every element of a list by the same positive count turns lookup into
integer division by that count. -/
private theorem flatMap_replicate_getD {α : Type} (u : List α) (c q : ℕ)
    (d : α) (hc : 0 < c) :
    (u.flatMap (fun a => List.replicate c a)).getD q d = u.getD (q / c) d := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih =>
      rw [List.flatMap_cons, getD_append]
      simp only [List.length_replicate]
      by_cases hq : q < c
      · have hdiv : q / c = 0 := Nat.div_eq_of_lt hq
        simp [hq, hdiv]
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hq)
        have hdiv : (c + r) / c = r / c + 1 := Nat.add_div_left r hc
        have hnot : ¬ c + r < c := by omega
        simp [hnot, hdiv]
        simpa [List.getD_eq_getElem?_getD] using ih r

/-- The transition counts in scaleWord are constant when the target length is a
multiple of the source length. -/
private def scaleWordAux {α : Type} (u : List α) (M n j : ℕ) : List α :=
  (u.zipIdx j).flatMap fun p =>
    List.replicate ((p.2 + 1) * M / n - p.2 * M / n) p.1

/-- One recursive step of the indexed scaling formula. -/
private theorem scaleWordAux_cons {α : Type} (a : α) (u : List α)
    (M n j : ℕ) :
    scaleWordAux (a :: u) M n j =
      List.replicate ((j + 1) * M / n - j * M / n) a ++
        scaleWordAux u M n (j + 1) := by
  change
    ((a :: u).zipIdx j).flatMap
        (fun p => List.replicate ((p.2 + 1) * M / n - p.2 * M / n) p.1) =
      List.replicate ((j + 1) * M / n - j * M / n) a ++
        (u.zipIdx (j + 1)).flatMap
          (fun p => List.replicate ((p.2 + 1) * M / n - p.2 * M / n) p.1)
  rw [List.zipIdx_cons']
  simp only [List.flatMap_cons]
  have hidx :
      (u.zipIdx j).map (Prod.map id (· + 1)) = u.zipIdx (j + 1) := by
    simpa [Nat.add_comm] using
      (List.map_snd_add_zipIdx_eq_zipIdx (l := u) (n := 1) (k := j))
  rw [hidx]

/-- A multiple of the source length gives exactly the same repetition count at every
source index. -/
private theorem scaleWordAux_multiple {α : Type} (u : List α)
    (M n c j : ℕ) (hM : M = n * c) (hn : 0 < n) :
    scaleWordAux u M n j = u.flatMap (fun a => List.replicate c a) := by
  induction u generalizing j with
  | nil => rfl
  | cons a u ih =>
      rw [scaleWordAux_cons]
      have hdiv (k : ℕ) : k * M / n = k * c := by
        calc
          k * M / n = k * (n * c) / n := by rw [hM]
          _ = n * (k * c) / n := by congr 1; ring
          _ = k * c := Nat.mul_div_cancel_left _ hn
      have hcount : (j + 1) * M / n - j * M / n = c := by
        calc
          _ = (j + 1) * c - j * c := by rw [hdiv (j + 1), hdiv j]
          _ = c := by
            rw [Nat.succ_mul]
            omega
      rw [hcount, ih (j + 1)]
      simp [List.flatMap_cons]

/-- Scaling a list to a length that is a multiple of its length is uniform repetition. -/
private theorem scaleWord_eq_flatMap {α : Type} (u : List α) (c : ℕ) :
    scaleWord u (u.length * c) =
      u.flatMap (fun a => List.replicate c a) := by
  cases u with
  | nil => simp [scaleWord]
  | cons a u =>
      change scaleWordAux (a :: u) ((a :: u).length * c) (a :: u).length 0 =
        (a :: u).flatMap (fun a => List.replicate c a)
      exact scaleWordAux_multiple (a :: u) ((a :: u).length * c)
        (a :: u).length c 0 rfl (by simp)

/-- The length of a uniform repetition. -/
private theorem flatMap_replicate_length {α : Type} (u : List α) (c : ℕ) :
    (u.flatMap (fun a => List.replicate c a)).length = u.length * c := by
  induction u with
  | nil => simp
  | cons a u ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_replicate,
        List.length_cons, ih]
      rw [Nat.succ_mul]
      omega

/-- The length of a scaled word when the target length is a multiple of its source length. -/
private theorem scaleWord_length_multiple {α : Type} (u : List α) (c : ℕ) :
    (scaleWord u (u.length * c)).length = u.length * c := by
  rw [scaleWord_eq_flatMap, flatMap_replicate_length]

/-- A scaled word has the source letter indexed by the quotient, whenever the target
length is an integer multiple of the source length. -/
private theorem scaleWord_getD_multiple {α : Type} (u : List α) (c : ℕ)
    (hc : 0 < c) (q : ℕ) (d : α) :
    (scaleWord u (u.length * c)).getD q d = u.getD (q / c) d := by
  rw [scaleWord_eq_flatMap]
  exact flatMap_replicate_getD u c q d hc

/-- The witness language is exactly the language defined by its cell equations. -/
theorem langK_iff_checks : langKChecksStatement := by
  intro K hK w
  constructor
  · intro hw
    change ∃ n : ℕ, 1 ≤ n ∧
      w.length = 4 * n * (midCount K + 1) ∧
      ∃ x y : ℕ → List (Fin 3),
        (∀ i, i ≤ midCount K → (x i).length = 2 * n) ∧
        (∀ i, 1 ≤ i → i + 1 ≤ pairCount K → (y i).length = 2 * n) ∧
        (y 0).length = 4 * n * (midCount K + 1) ∧
        y 0 = scaleWord (x 0) (4 * n * (midCount K + 1)) ∧
        (∀ i, 1 ≤ i → i ≤ midCount K → x i = y i) ∧
        (∀ i, 1 ≤ i → i + 3 ≤ K →
          x (midCount K + i) =
            scaleWord (y (midCount K + i)) (4 * n * midCount K - n * (i * (i - 1)))) ∧
        (∀ (p : ℕ) (hp : p < w.length), track w[p] 0 = (y 0).getD p 2) ∧
        (∀ (p : ℕ) (hp : p < w.length), p < 2 * n → track w[p] 1 = (x 0).getD p 2) ∧
        (∀ i, 1 ≤ i → i ≤ midCount K → ∀ (p : ℕ) (hp : p < w.length),
          2 * n * i ≤ p → p < 2 * n * (i + 1) →
            track w[p] (i + 1) = (x i).getD (p - 2 * n * i) 2) ∧
        (∀ i, 1 ≤ i → i + 1 ≤ pairCount K → ∀ (p : ℕ) (hp : p < w.length),
          2 * n * (2 * midCount K + 1) ≤ p →
            track w[p] (i + 1) =
              (y i).getD (p - 2 * n * (2 * midCount K + 1)) 2) ∧
        (∀ i, 1 ≤ i → i + 3 ≤ K → ∀ (p : ℕ) (hp : p < w.length),
          2 * n * (1 + i * (i - 1) / 2) ≤ p →
          p < 2 * n * (2 * midCount K + 1) →
            track w[p] (midCount K + i + 1) =
              (x (midCount K + i)).getD
                (p - 2 * n * (1 + i * (i - 1) / 2)) 2) at hw
    rcases hw with
      ⟨n, hn, hlenW, x, y, hxlen, hylen, _hy0len, hy0eq, hxy, hxscaled,
        htrack0, htrack1, htrackX, htrackY, htrackScaled⟩
    let m := midCount K
    let B := 2 * n
    let N := 4 * n * (m + 1)
    let Y := 2 * n * (2 * m + 1)
    let C := 2 * (m + 1)
    have hpair : pairCount K = m + (K - 2) := by
      simpa [m] using pairCount_eq_midCount_add K hK
    have hwlen : w.length = N := by
      simpa [N, m] using hlenW
    have hNmul : N = B * C := by
      dsimp [N, B, C]
      ring
    have hYB : Y + B = N := by
      dsimp [Y, B, N]
      ring
    have hCge : 1 ≤ C := by
      dsimp [C]
      omega
    have hCpos : 0 < C := by omega
    have hBlen : B ≤ w.length := by
      calc
        B = B * 1 := by simp
        _ ≤ B * C := by
          simpa using Nat.mul_le_mul_left B hCge
        _ = N := hNmul.symm
        _ = w.length := hwlen.symm
    refine ⟨n, hn, hlenW, ?_, ?_, ?_⟩
    · intro p hp
      have hpN : p < N := by simpa [hwlen] using hp
      have hpBC : p < B * C := by simpa [hNmul] using hpN
      have hq : p / C < B := (Nat.div_lt_iff_lt_mul hCpos).2 hpBC
      have hqW : p / C < w.length := hq.trans_le hBlen
      have hx0len : (x 0).length = B := by
        simpa [B] using hxlen 0 (by omega)
      have hscaleGet :
          (scaleWord (x 0) N).getD p 2 = (x 0).getD (p / C) 2 := by
        simpa [hx0len, hNmul] using
          (scaleWord_getD_multiple (x 0) C hCpos p 2)
      calc
        trackAt w p 0 = track w[p] 0 := trackAt_eq_track hp 0
        _ = (y 0).getD p 2 := htrack0 p hp
        _ = (scaleWord (x 0) N).getD p 2 := by rw [hy0eq]
        _ = (x 0).getD (p / C) 2 := hscaleGet
        _ = track w[p / C] 1 := (htrack1 (p / C) hqW hq).symm
        _ = trackAt w (p / C) 1 := (trackAt_eq_track hqW 1).symm
    · intro j hj hjm q hq
      have hjC : j + 1 ≤ C := by
        dsimp [C, m]
        omega
      have hleftBlock : B * j + q < B * (j + 1) :=
        blockSlice_lt B j q hq
      have hleft : B * j + q < w.length := by
        calc
          B * j + q < B * (j + 1) := hleftBlock
          _ ≤ B * C := Nat.mul_le_mul_left B hjC
          _ = N := hNmul.symm
          _ = w.length := hwlen.symm
      have hright : Y + q < w.length := by
        calc
          Y + q < Y + B := Nat.add_lt_add_left hq Y
          _ = N := hYB
          _ = w.length := hwlen.symm
      have hjpair : j + 1 ≤ pairCount K := by
        rw [hpair]
        exact Nat.add_le_add hjm (by omega)
      have hX := htrackX j hj hjm (B * j + q) hleft
        (Nat.le_add_right _ _) hleftBlock
      have hY := htrackY j hj hjpair (Y + q) hright (Nat.le_add_right _ _)
      calc
        trackAt w (B * j + q) (j + 1) =
            track w[B * j + q] (j + 1) := trackAt_eq_track hleft (j + 1)
        _ = (x j).getD q 2 := by simpa [B] using hX
        _ = (y j).getD q 2 := by rw [hxy j hj hjm]
        _ = track w[Y + q] (j + 1) := by simpa [Y, m] using hY.symm
        _ = trackAt w (Y + q) (j + 1) := (trackAt_eq_track hright (j + 1)).symm
    · intro i hi hiK q hq
      let T := i * (i - 1) / 2
      let c := 2 * m - T
      have hT : T ≤ m := by
        simpa [T, m] using triangular_le_midCount K i hiK
      have hcpos : 0 < c := by
        simpa [c, m, T] using scaled_block_positive K i hiK
      have hcount : 4 * n * m - n * (i * (i - 1)) = B * c := by
        simpa [B, m, c, T] using scaled_block_count K n i hiK
      have hSplus : B * (1 + T) + B * c = Y := by
        simpa [B, Y, c] using scaled_end_eq_tail n m T hT
      have hleftY : B * (1 + T) + q < Y := by
        calc
          B * (1 + T) + q < B * (1 + T) + B * c :=
            Nat.add_lt_add_left hq (B * (1 + T))
          _ = Y := hSplus
      have hYle : Y ≤ w.length := by
        calc
          Y ≤ Y + B := Nat.le_add_right _ _
          _ = N := hYB
          _ = w.length := hwlen.symm
      have hleft : B * (1 + T) + q < w.length :=
        hleftY.trans_le hYle
      have hqdiv : q / c < B := (Nat.div_lt_iff_lt_mul hcpos).2 hq
      have hright : Y + q / c < w.length := by
        calc
          Y + q / c < Y + B := Nat.add_lt_add_left hqdiv Y
          _ = N := hYB
          _ = w.length := hwlen.symm
      have hidx : m + i + 1 ≤ pairCount K := by
        rw [hpair]
        have hiKsub : i + 1 ≤ K - 2 := by omega
        simpa [Nat.add_assoc] using Nat.add_le_add_left hiKsub m
      have hylen' : (y (m + i)).length = B := by
        simpa [B] using hylen (m + i) (by omega) hidx
      have hscaleGet :
          (scaleWord (y (m + i)) (B * c)).getD q 2 =
            (y (m + i)).getD (q / c) 2 := by
        simpa [hylen'] using
          (scaleWord_getD_multiple (y (m + i)) c hcpos q 2)
      have hxscale' : x (m + i) = scaleWord (y (m + i)) (B * c) := by
        rw [hxscaled i hi hiK, hcount]
      have htrackS := htrackScaled i hi hiK (B * (1 + T) + q) hleft
        (Nat.le_add_right _ _) hleftY
      have hYtrack := htrackY (m + i) (by omega) hidx (Y + q / c) hright
        (Nat.le_add_right _ _)
      have hYtrack' :
          trackAt w (Y + q / c) (m + i + 1) =
            (y (m + i)).getD (q / c) 2 := by
        calc
          trackAt w (Y + q / c) (m + i + 1) =
              track w[Y + q / c] (m + i + 1) :=
            trackAt_eq_track hright (m + i + 1)
          _ = (y (m + i)).getD (q / c) 2 := by simpa [Y, m] using hYtrack
      calc
        trackAt w (B * (1 + T) + q) (m + i + 1) =
            track w[B * (1 + T) + q] (m + i + 1) :=
          trackAt_eq_track hleft (m + i + 1)
        _ = (x (m + i)).getD q 2 := by simpa [B, T] using htrackS
        _ = (scaleWord (y (m + i)) (B * c)).getD q 2 := by rw [hxscale']
        _ = (y (m + i)).getD (q / c) 2 := hscaleGet
        _ = trackAt w (Y + q / c) (m + i + 1) := hYtrack'.symm
  · intro hchecks
    rcases hchecks with ⟨n, hn, hlenW, hfirst, hsecond, hthird⟩
    let m := midCount K
    let B := 2 * n
    let N := 4 * n * (m + 1)
    let Y := 2 * n * (2 * m + 1)
    let C := 2 * (m + 1)
    let xZero := trackSlice w 0 1 B
    let yZero := trackSlice w 0 0 N
    let readX := fun j => trackSlice w (B * j) (j + 1) B
    let readY := fun j => trackSlice w Y (j + 1) B
    let y : ℕ → List (Fin 3) :=
      fun j => if j = 0 then yZero else if j + 1 ≤ pairCount K then readY j else []
    let x : ℕ → List (Fin 3) :=
      fun j =>
        if j = 0 then xZero
        else if j ≤ m then readX j
        else if j ≤ m + (K - 3) then
          scaleWord (y j) (4 * n * m - n * ((j - m) * (j - m - 1)))
        else []
    have hpair : pairCount K = m + (K - 2) := by
      simpa [m] using pairCount_eq_midCount_add K hK
    have hwlen : w.length = N := by
      simpa [N, m] using hlenW
    have hNmul : N = B * C := by
      dsimp [N, B, C]
      ring
    have hYB : Y + B = N := by
      dsimp [Y, B, N]
      ring
    have hCpos : 0 < C := by
      dsimp [C]
      omega
    have hxZeroLen : xZero.length = B := by
      simpa [xZero] using trackSlice_length w 0 1 B
    have hyZeroLen : yZero.length = N := by
      simpa [yZero] using trackSlice_length w 0 0 N
    have hscaleLen : (scaleWord xZero N).length = N := by
      simpa [hNmul, hxZeroLen] using (scaleWord_length_multiple xZero C)
    have hyZeroEq : yZero = scaleWord xZero N := by
      apply list_ext_getD (2 : Fin 3)
      · calc
          yZero.length = N := hyZeroLen
          _ = (scaleWord xZero N).length := hscaleLen.symm
      · intro p hp
        have hpN : p < N := by simpa [hyZeroLen] using hp
        have hpW : p < w.length := by simpa [hwlen] using hpN
        have hpBC : p < B * C := by rw [← hNmul]; exact hpN
        have hq : p / C < B := (Nat.div_lt_iff_lt_mul hCpos).2 hpBC
        have hscaleGet :
            (scaleWord xZero N).getD p 2 = xZero.getD (p / C) 2 := by
          simpa [hNmul, hxZeroLen] using
            (scaleWord_getD_multiple xZero C hCpos p 2)
        calc
          yZero.getD p 2 = trackAt w p 0 := by
            change (trackSlice w 0 0 N).getD p 2 = trackAt w p 0
            simpa using (trackSlice_getD_lt w 0 0 N p hpN)
          _ = trackAt w (p / C) 1 := hfirst p hpW
          _ = xZero.getD (p / C) 2 := by
            change trackAt w (p / C) 1 = (trackSlice w 0 1 B).getD (p / C) 2
            simpa using (trackSlice_getD_lt w 0 1 B (p / C) hq).symm
          _ = (scaleWord xZero N).getD p 2 := hscaleGet.symm
    have hx_len : ∀ j, j ≤ m → (x j).length = B := by
      intro j hj
      by_cases hj0 : j = 0
      · subst j
        simp [x, xZero, trackSlice]
      · simp [x, hj0, hj, readX, xZero, trackSlice]
    have hy_len : ∀ j, 1 ≤ j → j + 1 ≤ pairCount K → (y j).length = B := by
      intro j hj hjpair
      have hj0 : j ≠ 0 := by omega
      simp [y, hj0, hjpair, readY, yZero, trackSlice]
    have hy0_len : (y 0).length = N := by
      simp [y, yZero, trackSlice]
    have hy0_eq : y 0 = scaleWord (x 0) N := by
      have hx0 : x 0 = xZero := by simp [x, xZero]
      have hy0 : y 0 = yZero := by simp [y, yZero]
      rw [hx0, hy0]
      exact hyZeroEq
    have hxy : ∀ j, 1 ≤ j → j ≤ m → x j = y j := by
      intro j hj hjm
      have hj0 : j ≠ 0 := by omega
      have hjpair : j + 1 ≤ pairCount K := by
        rw [hpair]
        exact Nat.add_le_add hjm (by omega)
      have hxj : x j = readX j := by simp [x, hj0, hjm, readX]
      have hyj : y j = readY j := by simp [y, hj0, hjpair, readY]
      rw [hxj, hyj]
      apply list_ext_getD (2 : Fin 3)
      · change (trackSlice w (B * j) (j + 1) B).length =
          (trackSlice w Y (j + 1) B).length
        rw [trackSlice_length, trackSlice_length]
      · intro q hq
        have hqB : q < B := by
          change q < (trackSlice w (B * j) (j + 1) B).length at hq
          rw [trackSlice_length] at hq
          exact hq
        calc
          (readX j).getD q 2 = trackAt w (B * j + q) (j + 1) := by
            simpa [readX] using (trackSlice_getD_lt w (B * j) (j + 1) B q hqB)
          _ = trackAt w (Y + q) (j + 1) := hsecond j hj hjm q (by simpa [B] using hqB)
          _ = (readY j).getD q 2 := by
            simpa [readY] using (trackSlice_getD_lt w Y (j + 1) B q hqB).symm
    have hx_scaled :
        ∀ i, 1 ≤ i → i + 3 ≤ K →
          x (m + i) =
            scaleWord (y (m + i)) (4 * n * m - n * (i * (i - 1))) := by
      intro i hi hiK
      have hj0 : m + i ≠ 0 := by omega
      have hjm : ¬ m + i ≤ m := by omega
      have hjupper : m + i ≤ m + (K - 3) := by omega
      change
        (if m + i = 0 then xZero else
          if m + i ≤ m then readX (m + i) else
          if m + i ≤ m + (K - 3) then
            scaleWord (y (m + i))
              (4 * n * m - n * ((m + i - m) * (m + i - m - 1)))
          else []) =
        scaleWord (y (m + i)) (4 * n * m - n * (i * (i - 1)))
      rw [ite_eq_right hj0, ite_eq_right hjm, ite_eq_left hjupper]
      simp only [Nat.add_sub_cancel_left]
    have htrack0 :
        ∀ (p : ℕ) (hp : p < w.length), track w[p] 0 = (y 0).getD p 2 := by
      intro p hp
      have hpN : p < N := by simpa [hwlen] using hp
      have hy0 : y 0 = yZero := by simp [y, yZero]
      calc
        track w[p] 0 = trackAt w p 0 := (trackAt_eq_track hp 0).symm
        _ = yZero.getD p 2 := by
          change trackAt w p 0 = (trackSlice w 0 0 N).getD p 2
          simpa using (trackSlice_getD_lt w 0 0 N p hpN).symm
        _ = (y 0).getD p 2 := by rw [hy0]
    have htrack1 :
        ∀ (p : ℕ) (hp : p < w.length), p < B → track w[p] 1 = (x 0).getD p 2 := by
      intro p hp hpB
      have hx0 : x 0 = xZero := by simp [x, xZero]
      calc
        track w[p] 1 = trackAt w p 1 := (trackAt_eq_track hp 1).symm
        _ = xZero.getD p 2 := by
          change trackAt w p 1 = (trackSlice w 0 1 B).getD p 2
          simpa using (trackSlice_getD_lt w 0 1 B p hpB).symm
        _ = (x 0).getD p 2 := by rw [hx0]
    have htrackX :
        ∀ i, 1 ≤ i → i ≤ m → ∀ (p : ℕ) (hp : p < w.length),
          B * i ≤ p → p < B * (i + 1) →
            track w[p] (i + 1) = (x i).getD (p - B * i) 2 := by
      intro i hi him p hp hlow hhigh
      have hq : p - B * i < B := by
        have hstep : B * i + B = B * (i + 1) := by rw [Nat.mul_succ]
        omega
      have hsum : B * i + (p - B * i) = p := by omega
      have hi0 : i ≠ 0 := by omega
      have hxi : x i = readX i := by simp [x, hi0, him, readX]
      calc
        track w[p] (i + 1) = trackAt w p (i + 1) :=
          (trackAt_eq_track hp (i + 1)).symm
        _ = (readX i).getD (p - B * i) 2 := by
          rw [← hsum]
          simpa [readX] using
            (trackSlice_getD_lt w (B * i) (i + 1) B (p - B * i) hq).symm
        _ = (x i).getD (p - B * i) 2 := by rw [hxi]
    have htrackY :
        ∀ i, 1 ≤ i → i + 1 ≤ pairCount K → ∀ (p : ℕ) (hp : p < w.length),
          Y ≤ p →
            track w[p] (i + 1) = (y i).getD (p - Y) 2 := by
      intro i hi hipair p hp hlow
      have hpN : p < N := by simpa [hwlen] using hp
      have hq : p - Y < B := by omega
      have hsum : Y + (p - Y) = p := by
        calc
          Y + (p - Y) = (p - Y) + Y := Nat.add_comm _ _
          _ = p := Nat.sub_add_cancel hlow
      have hi0 : i ≠ 0 := by omega
      have hyi : y i = readY i := by simp [y, hi0, hipair, readY]
      calc
        track w[p] (i + 1) = trackAt w p (i + 1) :=
          (trackAt_eq_track hp (i + 1)).symm
        _ = (readY i).getD (p - Y) 2 := by
          rw [← hsum]
          simpa [readY] using
            (trackSlice_getD_lt w Y (i + 1) B (p - Y) hq).symm
        _ = (y i).getD (p - Y) 2 := by rw [hyi]
    have htrackScaled :
        ∀ i, 1 ≤ i → i + 3 ≤ K → ∀ (p : ℕ) (hp : p < w.length),
          B * (1 + i * (i - 1) / 2) ≤ p →
          p < Y →
            track w[p] (m + i + 1) =
              (x (m + i)).getD (p - B * (1 + i * (i - 1) / 2)) 2 := by
      intro i hi hiK p hp hlow hhigh
      let T := i * (i - 1) / 2
      let c := 2 * m - T
      have hT : T ≤ m := by
        simpa [T, m] using triangular_le_midCount K i hiK
      have hcpos : 0 < c := by
        simpa [c, m, T] using scaled_block_positive K i hiK
      have hSplus : B * (1 + T) + B * c = Y := by
        simpa [B, Y, c] using scaled_end_eq_tail n m T hT
      let q := p - B * (1 + T)
      have hhigh' : p < B * (1 + T) + B * c := by
        rw [hSplus]
        exact hhigh
      have hq : q < B * c := by
        dsimp [q]
        exact (Nat.sub_lt_iff_lt_add hlow).2 (lt_of_lt_of_eq hhigh' (Nat.add_comm _ _))
      have hsum : B * (1 + T) + q = p := by
        dsimp [q]
        calc
          B * (1 + T) + (p - B * (1 + T)) =
              (p - B * (1 + T)) + B * (1 + T) := Nat.add_comm _ _
          _ = p := Nat.sub_add_cancel hlow
      have hqdiv : q / c < B := (Nat.div_lt_iff_lt_mul hcpos).2 hq
      have hright : Y + q / c < w.length := by
        calc
          Y + q / c < Y + B := Nat.add_lt_add_left hqdiv Y
          _ = N := hYB
          _ = w.length := hwlen.symm
      have hidx : m + i + 1 ≤ pairCount K := by
        rw [hpair]
        have hiKsub : i + 1 ≤ K - 2 := by omega
        simpa [Nat.add_assoc] using Nat.add_le_add_left hiKsub m
      have hylen' : (y (m + i)).length = B :=
        hy_len (m + i) (by omega) hidx
      have hcount :
          4 * n * m - n * (i * (i - 1)) = B * c := by
        simpa [B, m, c, T] using scaled_block_count K n i hiK
      have hxval : x (m + i) = scaleWord (y (m + i)) (B * c) := by
        rw [hx_scaled i hi hiK, hcount]
      have hscaleGet :
          (scaleWord (y (m + i)) (B * c)).getD q 2 =
            (y (m + i)).getD (q / c) 2 := by
        simpa [hylen'] using
          (scaleWord_getD_multiple (y (m + i)) c hcpos q 2)
      have hcheck :
          trackAt w (B * (1 + T) + q) (m + i + 1) =
            trackAt w (Y + q / c) (m + i + 1) := by
        simpa [B, m, T, c] using hthird i hi hiK q hq
      have hyTrack :
          trackAt w (Y + q / c) (m + i + 1) =
            (y (m + i)).getD (q / c) 2 := by
        calc
          trackAt w (Y + q / c) (m + i + 1) =
              track w[Y + q / c] (m + i + 1) :=
            trackAt_eq_track hright (m + i + 1)
          _ = (y (m + i)).getD (q / c) 2 := by
            have h := htrackY (m + i) (by omega) hidx (Y + q / c) hright
              (Nat.le_add_right _ _)
            simpa using h
      calc
        track w[p] (m + i + 1) = trackAt w p (m + i + 1) :=
          (trackAt_eq_track hp (m + i + 1)).symm
        _ = trackAt w (B * (1 + T) + q) (m + i + 1) := by rw [← hsum]
        _ = trackAt w (Y + q / c) (m + i + 1) := hcheck
        _ = (y (m + i)).getD (q / c) 2 := hyTrack
        _ = (scaleWord (y (m + i)) (B * c)).getD q 2 := hscaleGet.symm
        _ = (x (m + i)).getD q 2 := by rw [hxval]
    change ∃ n' : ℕ, 1 ≤ n' ∧
      w.length = 4 * n' * (midCount K + 1) ∧
      ∃ x' y' : ℕ → List (Fin 3),
        (∀ i, i ≤ midCount K → (x' i).length = 2 * n') ∧
        (∀ i, 1 ≤ i → i + 1 ≤ pairCount K → (y' i).length = 2 * n') ∧
        (y' 0).length = 4 * n' * (midCount K + 1) ∧
        y' 0 = scaleWord (x' 0) (4 * n' * (midCount K + 1)) ∧
        (∀ i, 1 ≤ i → i ≤ midCount K → x' i = y' i) ∧
        (∀ i, 1 ≤ i → i + 3 ≤ K →
          x' (midCount K + i) =
            scaleWord (y' (midCount K + i)) (4 * n' * midCount K - n' * (i * (i - 1)))) ∧
        (∀ (p : ℕ) (hp : p < w.length), track w[p] 0 = (y' 0).getD p 2) ∧
        (∀ (p : ℕ) (hp : p < w.length), p < 2 * n' → track w[p] 1 = (x' 0).getD p 2) ∧
        (∀ i, 1 ≤ i → i ≤ midCount K → ∀ (p : ℕ) (hp : p < w.length),
          2 * n' * i ≤ p → p < 2 * n' * (i + 1) →
            track w[p] (i + 1) = (x' i).getD (p - 2 * n' * i) 2) ∧
        (∀ i, 1 ≤ i → i + 1 ≤ pairCount K → ∀ (p : ℕ) (hp : p < w.length),
          2 * n' * (2 * midCount K + 1) ≤ p →
            track w[p] (i + 1) =
              (y' i).getD (p - 2 * n' * (2 * midCount K + 1)) 2) ∧
        (∀ i, 1 ≤ i → i + 3 ≤ K → ∀ (p : ℕ) (hp : p < w.length),
          2 * n' * (1 + i * (i - 1) / 2) ≤ p →
          p < 2 * n' * (2 * midCount K + 1) →
            track w[p] (midCount K + i + 1) =
              (x' (midCount K + i)).getD
                (p - 2 * n' * (1 + i * (i - 1) / 2)) 2)
    refine ⟨n, hn, ?_, x, y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [N, m] using hlenW
    · simpa [B, m] using hx_len
    · simpa [B, m] using hy_len
    · simpa [N, m] using hy0_len
    · simpa [x, y, N, B, m, xZero, yZero] using hy0_eq
    · simpa [m] using hxy
    · simpa [m] using hx_scaled
    · exact htrack0
    · simpa [B] using htrack1
    · simpa [B, m] using htrackX
    · simpa [Y, m] using htrackY
    · simpa [B, m] using htrackScaled


end Agafonov.MultiheadLanguage
