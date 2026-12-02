import Agafonov.Algthermo.FiniteWindowCapital
import Agafonov.Algthermo.LanguageSelection
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin

/-!
# Resetting observation windows on an autonomous clock

The finite control remembers a word of observations of length less than
the window length. At the last letter of a window it places the last
wager before resetting the memory. Thus capital telescopes within each
window even though the potential is reset between windows. The positional
clock remains unchanged.
-/

namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators Classical

noncomputable section

/-- Observations during a physical interval of prescribed length. -/
def clockedWindow {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (a d : ℕ) : List (View b k) :=
  prefixList (fun j => ((fun i => x (G.position (a + j) i)), x (a + j))) d

theorem clockedWindow_length {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (a d : ℕ) :
    (clockedWindow G x a d).length = d :=
  prefix_length _ _

theorem clockedWindow_succ {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (a d : ℕ) :
    clockedWindow G x a (d + 1) =
      clockedWindow G x a d ++
        [(fun i => x (G.position (a + d) i), x (a + d))] :=
  AdaptiveMultiheadGambler.prefixList_snoc' _ _

/-- The physical history splits at any chosen window boundary. -/
theorem clockedWindow_append {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (x : ℕ → Fin b) (a d : ℕ) :
    clockedWindow G x 0 (a + d) =
      clockedWindow G x 0 a ++ clockedWindow G x a d := by
  induction d with
  | zero => simp only [Nat.add_zero, show clockedWindow G x a 0 = [] from rfl,
      List.append_nil]
  | succ d ih =>
      rw [show a + (d + 1) = a + d + 1 by omega,
        clockedWindow_succ, ih, clockedWindow_succ]
      simp only [Nat.zero_add, List.append_assoc]

namespace ObservationBets

/-- A virtual run factors through its state at the concatenation boundary. -/
theorem virtualCapital_append {b k : ℕ} {Q : Type}
    (R : ObservationBets b k Q) (s : Q) (u v : List (View b k)) :
    R.virtualCapital s (u ++ v) =
      R.virtualCapital s u * R.virtualCapital (u.foldl R.next s) v := by
  induction u generalizing s with
  | nil => simp [virtualCapital]
  | cons a u ih =>
      change R.multiplier s a.2 * R.virtualCapital (R.next s a) (u ++ v) =
        (R.multiplier s a.2 * R.virtualCapital (R.next s a) u) *
          R.virtualCapital (u.foldl R.next (R.next s a)) v
      rw [ih, mul_assoc]

/-- The last observation may update the window state, but the wager
uses only the old state and the proposed leader letter. -/
theorem windowWager_capital_step {b k : ℕ} {Q : Type}
    (R : ObservationBets b k Q) (hb : 0 < b)
    (B : Finset Q) (m : ℕ) (w : List (View b k))
    (obs : Fin k → Fin b) (a : Fin b) :
    R.windowPotential B m w * ((b : ℚ) * R.windowWager B m w a) =
      R.windowPotential B m (w ++ [(obs, a)]) := by
  let V := R.windowPotential B m w
  let W := R.windowPotential B m (w ++ [(obs, a)])
  have hV : 0 < V := zero_lt_one.trans_le (R.one_le_windowPotential B m w)
  have hbq : (0 : ℚ) < b := Nat.cast_pos.mpr hb
  have hden : (b : ℚ) * V ≠ 0 := (mul_pos hbq hV).ne'
  unfold windowWager
  rw [R.windowPotential_last B m w (fun _ => a) obs a]
  change V * ((b : ℚ) * (W / ((b : ℚ) * V))) = W
  calc
    _ = ((b : ℚ) * V) * (W / ((b : ℚ) * V)) := by ring
    _ = W := by field_simp [hden]

end ObservationBets

/-- All words strictly shorter than the fixed window form a finite bank. -/
private def windowWordBank (A : Type) [Fintype A] (m : ℕ) :
    Finset (List A) :=
  (Finset.univ : Finset (Σ i : Fin m, Fin i.val → A)).image
    (fun p => List.ofFn p.2)

private theorem windowWordBank_mem {A : Type} [Fintype A] (m : ℕ)
    (w : List A) : w ∈ windowWordBank A m ↔ w.length < m := by
  unfold windowWordBank
  constructor
  · intro h
    obtain ⟨⟨i, f⟩, _, rfl⟩ := Finset.mem_image.mp h
    rw [List.length_ofFn]
    exact i.isLt
  · intro h
    exact Finset.mem_image.mpr
      ⟨⟨⟨w.length, h⟩, w.get⟩, Finset.mem_univ _, List.ofFn_get w⟩

/-- The last update of a complete observation window erases the word. -/
private def windowAdvance {A : Type} (m : ℕ) (w : List A) (v : A) :
    List A :=
  if (w ++ [v]).length < m then w ++ [v] else []

private theorem windowAdvance_length {A : Type} (m : ℕ) (hm : 0 < m)
    (w : List A) (v : A) : (windowAdvance m w v).length < m := by
  unfold windowAdvance
  split_ifs with h
  · exact h
  · exact hm

/-- The resetting window machine is a finite oblivious gambler.
The identity includes the final wager of a complete window and the
capital at every incomplete window, with the original clock unchanged. -/
theorem exists_clockedWindowGambler {b t q k : ℕ} {Q : Type}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (R : ObservationBets b k Q) (B : Finset Q)
    (m : ℕ) (hm : 0 < m) (x : ℕ → Fin b) :
    ∃ p : ℕ, ∃ H : MultiheadGambler (Fin b) (Fin t) (Fin p) k,
      (∀ n i, H.position n i = G.position n i) ∧
      ∀ j d, d ≤ m →
        H.normalizedCapital x (j * m + d) *
            (R.windowPotential B m [] : ℝ) =
          H.normalizedCapital x (j * m) *
            (R.windowPotential B m (clockedWindow G x (j * m) d) : ℝ) := by
  classical
  have hb : 0 < b := by
    have hc : 2 ≤ b := by simpa only [Fintype.card_fin] using G.alphabet_card
    omega
  let F := windowWordBank (View b k) m
  let p := Fintype.card ↥F
  let e : ↥F ≃ Fin p := Fintype.equivFin ↥F
  let encode : (w : List (View b k)) → w.length < m → Fin p :=
    fun w hw => e ⟨w, (windowWordBank_mem m w).2 hw⟩
  let decode : Fin p → List (View b k) := fun s => (e.symm s).val
  have hdecode (w : List (View b k)) (hw : w.length < m) :
      decode (encode w hw) = w := by
    change (e.symm (e ⟨w, (windowWordBank_mem m w).2 hw⟩)).val = w
    rw [Equiv.symm_apply_apply]
  let initial : Fin p := encode [] hm
  let update : Fin p → (Fin k → Fin b) → Fin b → Fin p :=
    fun s obs a => encode (windowAdvance m (decode s) (obs, a))
      (windowAdvance_length m hm (decode s) (obs, a))
  let wager : Fin p → Fin b → ℚ :=
    fun s a => R.windowWager B m (decode s) a
  have hw0 (s : Fin p) (a : Fin b) : 0 ≤ wager s a :=
    (R.windowWager_pos hb B m (decode s) a).le
  have hw1 (s : Fin p) : (∑ a : Fin b, wager s a) = 1 :=
    R.windowWager_sum hb B m (decode s)
  let H := withAutonomousClock G initial update wager hw0 hw1
  have hposition (n : ℕ) (i : Fin k) :
      H.position n i = G.position n i :=
    withAutonomousClock_position G initial update wager hw0 hw1 n i
  have hobs (n : ℕ) :
      (fun i => x (H.position n i)) = fun i => x (G.position n i) := by
    funext i
    rw [hposition n i]
  have hnext (n : ℕ) :
      decode (H.betState x (n + 1)) =
        windowAdvance m (decode (H.betState x n))
          (fun i => x (G.position n i), x n) := by
    change decode (update (H.betState x n)
      (fun i => x (H.position n i)) (x n)) = _
    rw [hobs n]
    exact hdecode _ (windowAdvance_length m hm (decode (H.betState x n))
      (fun i => x (G.position n i), x n))
  have hfactor (n : ℕ) :
      (R.windowPotential B m (decode (H.betState x n)) : ℝ) *
        H.factor (H.betState x n) (x n) =
      (R.windowPotential B m (decode (H.betState x n) ++
        [(fun i => x (G.position n i), x n)]) : ℝ) := by
    have hrat := R.windowWager_capital_step hb B m
      (decode (H.betState x n)) (fun i => x (G.position n i)) (x n)
    change (R.windowPotential B m (decode (H.betState x n)) : ℝ) *
      ((Fintype.card (Fin b) : ℝ) *
        (R.windowWager B m (decode (H.betState x n)) (x n) : ℝ)) = _
    rw [Fintype.card_fin]
    exact_mod_cast hrat
  have hword (a : ℕ) (ha : decode (H.betState x a) = []) :
      ∀ d, d < m →
        decode (H.betState x (a + d)) = clockedWindow G x a d := by
    intro d
    induction d with
    | zero =>
        intro _
        exact ha
    | succ d ih =>
        intro hd
        rw [show a + (d + 1) = a + d + 1 by omega, hnext,
          ih (by omega)]
        unfold windowAdvance
        rw [← clockedWindow_succ]
        have hlen : (clockedWindow G x a (d + 1)).length < m := by
          rw [clockedWindow_length]
          exact hd
        rw [if_pos hlen]
  have hreset (a : ℕ) (ha : decode (H.betState x a) = []) :
      decode (H.betState x (a + m)) = [] := by
    let d := m - 1
    have hd : d < m := by omega
    have he : a + m = a + d + 1 := by omega
    rw [he, hnext, hword a ha d hd]
    unfold windowAdvance
    rw [← clockedWindow_succ]
    have hlen : ¬ (clockedWindow G x a (d + 1)).length < m := by
      rw [clockedWindow_length]
      omega
    rw [if_neg hlen]
  have hcapital (a : ℕ) (ha : decode (H.betState x a) = []) :
      ∀ d, d ≤ m →
        H.normalizedCapital x (a + d) *
            (R.windowPotential B m [] : ℝ) =
          H.normalizedCapital x a *
            (R.windowPotential B m (clockedWindow G x a d) : ℝ) := by
    intro d
    induction d with
    | zero =>
        intro _
        rfl
    | succ d ih =>
        intro hd
        have hf := hfactor (a + d)
        rw [hword a ha d (by omega), ← clockedWindow_succ] at hf
        rw [show a + (d + 1) = a + d + 1 by omega]
        change (H.normalizedCapital x (a + d) *
            H.factor (H.betState x (a + d)) (x (a + d))) *
            (R.windowPotential B m [] : ℝ) = _
        calc
          _ = (H.normalizedCapital x (a + d) *
                (R.windowPotential B m [] : ℝ)) *
              H.factor (H.betState x (a + d)) (x (a + d)) := by ring
          _ = (H.normalizedCapital x a *
                (R.windowPotential B m (clockedWindow G x a d) : ℝ)) *
              H.factor (H.betState x (a + d)) (x (a + d)) := by
                rw [ih (by omega)]
          _ = H.normalizedCapital x a *
              ((R.windowPotential B m (clockedWindow G x a d) : ℝ) *
                H.factor (H.betState x (a + d)) (x (a + d))) := by ring
          _ = _ := by rw [hf]
  have hboundary (j : ℕ) : decode (H.betState x (j * m)) = [] := by
    induction j with
    | zero =>
        rw [Nat.zero_mul]
        exact hdecode [] hm
    | succ j ih =>
        rw [Nat.succ_mul]
        exact hreset (j * m) ih
  exact ⟨p, H, hposition, fun j d hd => hcapital (j * m) (hboundary j) d hd⟩

/-- The countable betting run over a physical interval is dominated
by the finite window potential times its capital at the boundary. -/
theorem clockedVirtualCapital_window_le {b t q k : ℕ} {Q : Type}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (R : ObservationBets b k Q) (B : Finset Q)
    (hout : ∀ s ∉ B, ∀ a, R.multiplier s a = 1)
    (m : ℕ) (x : ℕ → Fin b) (a d : ℕ) (hd : d ≤ m) :
    (R.virtualCapital R.start (clockedWindow G x 0 (a + d)) : ℝ) ≤
      (R.virtualCapital R.start (clockedWindow G x 0 a) : ℝ) *
        (R.windowPotential B m (clockedWindow G x a d) : ℝ) := by
  rw [clockedWindow_append, R.virtualCapital_append, Rat.cast_mul]
  have hw : (clockedWindow G x a d).length ≤ m := by
    rw [clockedWindow_length]
    exact hd
  have h := R.virtualCapital_le_windowPotential B hout m
    (clockedWindow G x a d) hw
    ((clockedWindow G x 0 a).foldl R.next R.start)
  have hreal :
      (R.virtualCapital ((clockedWindow G x 0 a).foldl R.next R.start)
        (clockedWindow G x a d) : ℝ) ≤
      (R.windowPotential B m (clockedWindow G x a d) : ℝ) := by
    exact_mod_cast h
  exact mul_le_mul_of_nonneg_left hreal
    (by exact_mod_cast (R.virtualCapital_pos R.start (clockedWindow G x 0 a)).le)

/-- A single fixed window length gives an autonomous finite machine
dominating the countable capital up to one reserve factor per window.
The estimate holds at every physical cutoff, including empty and
incomplete windows. -/
theorem exists_clockedWindow_domination {b t q k : ℕ} {Q : Type}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k)
    (R : ObservationBets b k Q) (B : Finset Q)
    (hout : ∀ s ∉ B, ∀ a, R.multiplier s a = 1)
    (m : ℕ) (hm : 0 < m) (x : ℕ → Fin b) :
    ∃ p : ℕ, ∃ H : MultiheadGambler (Fin b) (Fin t) (Fin p) k,
      (∀ n i, H.position n i = G.position n i) ∧
      ∀ n, (R.virtualCapital R.start (clockedWindow G x 0 n) : ℝ) ≤
        H.normalizedCapital x n *
          (1 + (m : ℝ) * (B.card : ℝ)) ^ (n / m + 1) := by
  obtain ⟨p, H, hpos, hcapital⟩ :=
    exists_clockedWindowGambler G R B m hm x
  let C : ℝ := R.windowPotential B m []
  let V : ℕ → ℝ := fun n => R.virtualCapital R.start (clockedWindow G x 0 n)
  let D := H.normalizedCapital x
  have hstep (j d : ℕ) (hd : d ≤ m)
      (hbase : V (j * m) ≤ D (j * m) * C ^ j) :
      V (j * m + d) ≤ D (j * m + d) * C ^ (j + 1) := by
    let W : ℝ := R.windowPotential B m (clockedWindow G x (j * m) d)
    have hW : 0 ≤ W := by
      change (0 : ℝ) ≤
        (R.windowPotential B m (clockedWindow G x (j * m) d) : ℝ)
      exact_mod_cast (zero_le_one.trans
        (R.one_le_windowPotential B m (clockedWindow G x (j * m) d)))
    have hcap : D (j * m + d) * C = D (j * m) * W :=
      hcapital j d hd
    calc
      _ ≤ V (j * m) * W :=
        clockedVirtualCapital_window_le G R B hout m x (j * m) d hd
      _ ≤ (D (j * m) * C ^ j) * W := mul_le_mul_of_nonneg_right hbase hW
      _ = (D (j * m) * W) * C ^ j := by ring
      _ = (D (j * m + d) * C) * C ^ j := by rw [hcap]
      _ = D (j * m + d) * C ^ (j + 1) := by rw [pow_succ]; ring
  have hboundary (j : ℕ) : V (j * m) ≤ D (j * m) * C ^ j := by
    induction j with
    | zero =>
        have hV : V 0 = 1 := by
          change ((1 : ℚ) : ℝ) = 1
          exact Rat.cast_one
        have hD : D 0 = 1 := rfl
        simp only [Nat.zero_mul, hV, hD, pow_zero, mul_one, le_refl]
    | succ j ih =>
        rw [Nat.succ_mul]
        exact hstep j m le_rfl ih
  have hC : C = 1 + (m : ℝ) * (B.card : ℝ) := by
    change (R.windowPotential B m [] : ℝ) = 1 + (m : ℝ) * (B.card : ℝ)
    exact_mod_cast (R.windowPotential_nil B m)
  refine ⟨p, H, hpos, ?_⟩
  intro n
  let j := n / m
  let d := n % m
  have hd : d ≤ m := (Nat.mod_lt n hm).le
  have he : j * m + d = n := by
    simpa only [j, d, Nat.mul_comm m (n / m)] using Nat.div_add_mod n m
  have h := hstep j d hd (hboundary j)
  rw [he, hC] at h
  exact h

/-- Positive density carries exponential gain from selected rank to
physical time, without assuming convergence of the selection frequency. -/
theorem exponentialGain_retained (P : ℕ → Prop) (hP : PositiveDensity P)
    (d : ℕ → ℝ) (hg : ExponentialGain d) :
    ExponentialGain (fun n => d (retained P n)) := by
  obtain ⟨δ, hδ, htail⟩ := positiveDensity_retained_lower P hP
  obtain ⟨N, hN⟩ := eventually_atTop.1 htail
  obtain ⟨c, hc, hgain⟩ := hg
  refine ⟨c ^ δ, Real.one_lt_rpow hc hδ, ?_⟩
  intro K
  obtain ⟨j, hj, hgj⟩ := hgain (max N K)
  obtain ⟨n, _, hrank⟩ := positiveDensity_rank_exists P hP j
  have hjn : j ≤ n := by
    rw [← hrank]
    exact retained_le P n
  have hbound : δ * (n : ℝ) ≤ (j : ℝ) := by
    have h := hN n ((le_max_left N K).trans (hj.trans hjn))
    rwa [hrank] at h
  refine ⟨n, (le_max_right N K).trans (hj.trans hjn), ?_⟩
  calc
    (c ^ δ) ^ n = c ^ (δ * (n : ℝ)) :=
      (Real.rpow_mul_natCast (zero_le_one.trans hc.le) δ n).symm
    _ ≤ c ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_le hc.le hbound
    _ = c ^ j := Real.rpow_natCast c j
    _ ≤ d j := hgj
    _ = d (retained P n) := congrArg d hrank.symm

end

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.clockedWindow_length
#print axioms Agafonov.Algthermo.clockedWindow_succ
#print axioms Agafonov.Algthermo.clockedWindow_append
#print axioms Agafonov.Algthermo.ObservationBets.virtualCapital_append
#print axioms Agafonov.Algthermo.ObservationBets.windowWager_capital_step
#print axioms Agafonov.Algthermo.exists_clockedWindowGambler
#print axioms Agafonov.Algthermo.clockedVirtualCapital_window_le
#print axioms Agafonov.Algthermo.exists_clockedWindow_domination
#print axioms Agafonov.Algthermo.exponentialGain_retained
