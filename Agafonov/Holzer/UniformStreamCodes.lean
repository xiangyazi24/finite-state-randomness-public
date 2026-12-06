module
public import Agafonov.Holzer.UniformStreamFragments
public import Agafonov.Holzer.UniformCWStream
public import Agafonov.Holzer.UniformIndexedArithmetic
@[expose] public section

/-!
# Numerical data of a stream

Holzer (2002), Theorem 8. The address and the packed pair of map codes of a
stream descriptor are computed as register functions of the length and the
instruction index; the packed label decodes back to the instruction applied
to the symbol under the addressed cell.
-/

namespace Agafonov.Holzer

noncomputable section

section Data

variable (S : CWStreamSpec)

/-- The cell read by the instruction at `(n, t)`. -/
def streamAddr (a : Fin 2 → ℕ) : ℕ := (S.descriptor (a 0) (a 1)).2.1 + 1

/-- The packed label of the instruction at `(n, t)`; zero past the depth. -/
def streamInfo (a : Fin 2 → ℕ) : ℕ :=
  (if a 1 < S.depth (a 0) then 1 else 0) *
    (1 + (S.descriptor (a 0) (a 1)).2.2.1 +
      S.b ^ S.b * (S.descriptor (a 0) (a 1)).2.2.2)

/-- The largest packed label. -/
def streamLabelBound : ℕ := S.b ^ S.b * S.b ^ S.b

/-- Apply the map selected by a packed label and a symbol bit. -/
def streamDecode (r : ℕ) (bit : Bool) (d : Fin S.b) : Fin S.b :=
  cwMapDecodeNat S.b (if bit then (r - 1) / S.b ^ S.b else (r - 1) % S.b ^ S.b) d

theorem streamAddr_regComp (hS : CWStreamIndexable S) : RegComp 2 (streamAddr S) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.add (regComp_of_lindexed hS.2.2.1) (RegComp.const 2 1))

theorem streamDepth_regComp (hS : CWStreamIndexable S) :
    RegComp 2 (fun a => S.depth (a 0)) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.comp (g := fun _ => fun a : Fin 2 → ℕ => a 0)
      (regComp_of_lindexed hS.1) (fun _ => RegComp.coord 2 0))

theorem streamInfo_regComp (hS : CWStreamIndexable S) : RegComp 2 (streamInfo S) :=
  RegComp.of_eq (fun _ => rfl)
    (RegComp.mul
      (RegComp.indLt (RegComp.coord 2 1) (streamDepth_regComp S hS))
      (RegComp.add
        (RegComp.add (RegComp.const 2 1) (regComp_of_lindexed hS.2.2.2.1))
        (RegComp.mul (RegComp.const 2 (S.b ^ S.b))
          (regComp_of_lindexed hS.2.2.2.2))))

theorem streamInfo_pair (n t : ℕ) :
    streamInfo S ![n, t] =
      (if t < S.depth n then 1 else 0) *
        (1 + (S.descriptor n t).2.2.1 + S.b ^ S.b * (S.descriptor n t).2.2.2) :=
  rfl

theorem streamAddr_pair (n t : ℕ) :
    streamAddr S ![n, t] = (S.descriptor n t).2.1 + 1 :=
  rfl

theorem stream_codes_lt (n t : ℕ) (ht : t < S.depth n) :
    (S.descriptor n t).2.2.1 < S.b ^ S.b ∧ (S.descriptor n t).2.2.2 < S.b ^ S.b := by
  obtain h | h := S.descriptor_valid n t ht
  · rcases h with ⟨_, _, hz, hB⟩
    exact ⟨hB, hz ▸ hB⟩
  · rcases h with ⟨_, _, hz, ho⟩
    exact ⟨hz, ho⟩

theorem streamInfo_le (n t : ℕ) : streamInfo S ![n, t] ≤ streamLabelBound S := by
  rw [streamInfo_pair]
  by_cases ht : t < S.depth n
  · obtain ⟨hz, ho⟩ := stream_codes_lt S n t ht
    rw [ite_eq_left ht, one_mul]
    unfold streamLabelBound
    have h1 : S.b ^ S.b * ((S.descriptor n t).2.2.2 + 1) ≤ S.b ^ S.b * S.b ^ S.b :=
      Nat.mul_le_mul_left _ ho
    have h2 : S.b ^ S.b * ((S.descriptor n t).2.2.2 + 1) =
        S.b ^ S.b * (S.descriptor n t).2.2.2 + S.b ^ S.b := by ring
    omega
  · rw [ite_eq_right ht, zero_mul]
    exact Nat.zero_le _

theorem streamInfo_eq_zero_iff (n t : ℕ) : streamInfo S ![n, t] = 0 ↔ ¬ t < S.depth n := by
  rw [streamInfo_pair]
  by_cases ht : t < S.depth n
  · rw [ite_eq_left ht]
    simp [ht]
  · rw [ite_eq_right ht]
    simp [ht]

theorem stream_pack_mod (zc oc : ℕ) (hz : zc < S.b ^ S.b) :
    (1 + zc + S.b ^ S.b * oc - 1) % S.b ^ S.b = zc := by
  have h : 1 + zc + S.b ^ S.b * oc - 1 = zc + S.b ^ S.b * oc := by omega
  rw [h, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hz

theorem stream_pack_div (zc oc : ℕ) (hz : zc < S.b ^ S.b) :
    (1 + zc + S.b ^ S.b * oc - 1) / S.b ^ S.b = oc := by
  have h : 1 + zc + S.b ^ S.b * oc - 1 = zc + S.b ^ S.b * oc := by omega
  have hpos : 0 < S.b ^ S.b := by omega
  rw [h, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hz, zero_add]

theorem read_letter (w : List Bool) (c : Fin (w.length + 2)) (j : ℕ) (hj : j < w.length)
    (hc : c.val = j + 1) : HolzerRead w c = .letter (w[j]'hj) := by
  unfold HolzerRead
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  have : c.val - 1 = j := by omega
  simp [this]

/-- The packed label and the symbol under the addressed cell reproduce the
stream instruction (Holzer, Theorem 8). -/
theorem streamDecode_sem (w : List Bool) (t : ℕ) (ht : t < S.depth w.length)
    (d : Fin S.b) (c : Fin (w.length + 2))
    (hc : c.val = min (streamAddr S ![w.length, t]) (w.length + 1)) :
    streamDecode S (streamInfo S ![w.length, t])
        (decide (HolzerRead w c = .letter true)) d =
      cwStreamApply (HolzerBPInput w) (cwStreamInstruction S w.length t) d := by
  have hinst : cwStreamInstruction S w.length t = cwStreamDecodeDescriptor S w.length t :=
    ite_eq_left ht
  have hinfo : streamInfo S ![w.length, t] =
      1 + (S.descriptor w.length t).2.2.1 +
        S.b ^ S.b * (S.descriptor w.length t).2.2.2 := by
    rw [streamInfo_pair, ite_eq_left ht, one_mul]
  rw [hinst, hinfo]
  obtain ⟨hz, ho⟩ := stream_codes_lt S w.length t ht
  obtain h | h := S.descriptor_valid w.length t ht
  · rcases h with ⟨htag, _, hzo, _⟩
    have hd : cwStreamDecodeDescriptor S w.length t =
        .constMap (cwMapDecodeNat S.b (S.descriptor w.length t).2.2.1) := by
      unfold cwStreamDecodeDescriptor
      simp [htag]
    rw [hd]
    unfold streamDecode
    rw [stream_pack_mod S _ _ hz, stream_pack_div S _ _ hz, ← hzo]
    cases decide (HolzerRead w c = .letter true) <;> rfl
  · rcases h with ⟨htag, haddr, _, _⟩
    have hd : cwStreamDecodeDescriptor S w.length t =
        .queryMap ⟨(S.descriptor w.length t).2.1, haddr⟩
          (cwMapDecodeNat S.b (S.descriptor w.length t).2.2.1)
          (cwMapDecodeNat S.b (S.descriptor w.length t).2.2.2) := by
      unfold cwStreamDecodeDescriptor
      simp [htag, haddr]
    rw [hd]
    have hcv : c.val = (S.descriptor w.length t).2.1 + 1 := by
      rw [hc, streamAddr_pair]
      omega
    have hread := read_letter w c _ haddr hcv
    unfold streamDecode
    rw [stream_pack_mod S _ _ hz, stream_pack_div S _ _ hz, hread]
    simp only [cwStreamApply, HolzerBPInput]
    by_cases hb : w[(S.descriptor w.length t).2.1]'haddr = true <;> simp [hb]

end Data

theorem rBase_pair (n t : ℕ) : rBase (![n, t] : Fin 2 → ℕ) = n + t + 5 := by
  simp [rBase, holzerIndexNorm, List.ofFn_succ]
  omega

theorem stream_poly_bound (A e n t : ℕ) (hA : 0 < A) (ht : t ≤ A * (n + 1) ^ e) :
    n + t + 5 ≤ (n + 2) ^ (A + e + 2) := by
  have hx : 2 ≤ n + 2 := by omega
  have h1 : (n + 1) ^ e ≤ (n + 2) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : A ≤ (n + 2) ^ A := (Nat.lt_pow_self (by omega)).le
  have h3 : t ≤ (n + 2) ^ (A + e) := by
    calc t ≤ A * (n + 1) ^ e := ht
      _ ≤ (n + 2) ^ A * (n + 2) ^ e := Nat.mul_le_mul h2 h1
      _ = (n + 2) ^ (A + e) := (pow_add _ _ _).symm
  have h4 : n + 2 ≤ (n + 2) ^ (A + e) := Nat.le_self_pow (by omega) _
  have h5 : (n + 2) ^ (A + e + 2) = (n + 2) ^ (A + e) * (n + 2) * (n + 2) := by ring
  rw [h5]
  generalize (n + 2) ^ (A + e) = u at *
  have h6 : u * 2 * 2 ≤ u * (n + 2) * (n + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left u hx) hx
  omega

/-- A fixed degree of register capacity covers the register programs on every
instruction index up to the depth (Holzer, Theorem 8). -/
theorem stream_capacity (S : CWStreamSpec) (hS : HolzerIndexedUnary S.depth) (c : ℕ) :
    ∃ dd, 1 ≤ dd ∧ ∀ n t, t ≤ S.depth n → rCap ![n, t] c ≤ headCap n dd := by
  obtain ⟨A, e, hA, hb⟩ := holzerIndexedUnary_polynomial hS
  refine ⟨(A + e + 2) * (c + 1), ?_, ?_⟩
  · have : 1 ≤ A + e + 2 := by omega
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · intro n t ht
    unfold rCap headCap
    rw [rBase_pair, pow_mul]
    exact Nat.pow_le_pow_left (stream_poly_bound A e n t hA (ht.trans (hb n))) _

end

end Agafonov.Holzer
