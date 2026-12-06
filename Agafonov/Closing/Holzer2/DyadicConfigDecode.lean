module
public import Agafonov.Closing.Holzer2.BussDyadicFields
public import Agafonov.Closing.Holzer2.DyadicConfigWord
@[expose] public section

/-!
# Decode a dyadic configuration row by its fields

Holzer (2002), Lemma 7. Each row is either the zero relay, a
source slot recovered by the fixed binary slices, or padding.
A padding row has no outgoing edge, and no edge enters it.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- The state and positions determine the encoded source configuration. -/
theorem dyadicConfig_eq {k q n : ℕ} {c d : HolzerConfig k q n}
    (hs : c.state = d.state) (hp : c.pos = d.pos) : c = d := by
  cases c
  cases d
  cases hs
  cases hp
  rfl

/-- The fixed state field and leading padding in a live payload. -/
def dyadicPayloadState (k n v : ℕ) : ℕ :=
  v / 2 ^ (k + 1 + dyadicPositionBits n * k)

/-- The marked position of one head in a live payload. -/
def dyadicPayloadPosition (k n v : ℕ) (i : Fin k) : ℕ :=
  bussBinaryField (k + 1 + dyadicPositionBits n * i.val) (dyadicPositionBits n) v

/-- One saved data bit in a live payload. -/
def dyadicPayloadBuffer (k v : ℕ) (i : Fin k) : Fin 2 :=
  ⟨bussBinaryField (1 + i.val) 1 v, by simpa using bussBinaryField_lt (1 + i.val) 1 v⟩

/-- The pending or selected mode in the least significant bit. -/
def dyadicPayloadMode (v : ℕ) : Fin 2 :=
  ⟨bussBinaryField 0 1 v, by simpa using bussBinaryField_lt 0 1 v⟩

/-- Recover the zero relay, or the fields of a legal live row.
Out-of-range state or position fields identify padding. -/
def dyadicConfigDecode (k q n : ℕ) (j : Fin (dyadicConfigWidth k q n)) :
    Option (LayerGapConfigSlot k q n) := by
  classical
  exact if j.val = 0 then some layerGapAcceptSlot
    else
      let v := j.val - 1
      if h : dyadicPayloadState k n v < q ∧ ∀ i, dyadicPayloadPosition k n v i < n + 2 then
        some (.inr (⟨⟨_, h.1⟩, fun i => ⟨_, h.2 i⟩⟩, dyadicPayloadBuffer k v, dyadicPayloadMode v))
      else none

/-- All embedded slots are recovered by the local decoder. -/
theorem dyadicConfigDecode_embed {k q n : ℕ} (s : LayerGapConfigSlot k q n) :
    dyadicConfigDecode k q n (dyadicConfigEmbedding k q n s) = some s := by
  cases s with
  | inl x =>
      have h : x = 0 := Subsingleton.elim _ _
      subst x
      change dyadicConfigDecode k q n (dyadicConfigEmbedding k q n layerGapAcceptSlot) =
        some layerGapAcceptSlot
      rw [dyadicConfigDecode, ite_eq_left (dyadicConfigEmbedding_accept k q n)]
  | inr x =>
      obtain ⟨c, buf, m⟩ := x
      let r := dyadicConfigEmbedding k q n (.inr (c, buf, m))
      let v := r.val - 1
      have hz : r.val ≠ 0 := (dyadicConfigEmbedding_live_pos c buf m).ne'
      have hs : dyadicPayloadState k n v = c.state.val :=
        dyadicConfigEmbedding_state_field c buf m
      have hp (i : Fin k) : dyadicPayloadPosition k n v i = (c.pos i).val :=
        dyadicConfigEmbedding_position_field c buf m i
      have hv : dyadicPayloadState k n v < q ∧ ∀ i, dyadicPayloadPosition k n v i < n + 2 :=
        ⟨by rw [hs]; exact c.state.isLt, fun i => by rw [hp i]; exact (c.pos i).isLt⟩
      have hcfg : (⟨⟨_, hv.1⟩, fun i => ⟨_, hv.2 i⟩⟩ : HolzerConfig k q n) = c := by
        exact dyadicConfig_eq (Fin.ext hs) (funext fun i => Fin.ext (hp i))
      have hb : dyadicPayloadBuffer k v = buf :=
        funext fun i => Fin.ext (dyadicConfigEmbedding_buffer_bit c buf m i)
      have hm : dyadicPayloadMode v = m := Fin.ext (dyadicConfigEmbedding_mode_field c buf m)
      change dyadicConfigDecode k q n r = _
      rw [dyadicConfigDecode, ite_eq_right hz, dite_eq_left hv, hcfg, hb, hm]

private theorem dyadicReassemble (v off width count : ℕ) :
    headRadixValue (2 ^ width) (fun i : Fin count =>
      (⟨bussBinaryField (off + width * i.val) width v,
        bussBinaryField_lt _ _ _⟩ : Fin (2 ^ width))) =
      bussBinaryField off (width * count) v := by
  let x : Fin ((2 ^ width) ^ count) :=
    ⟨bussBinaryField off (width * count) v, by
      rw [← pow_mul]
      exact bussBinaryField_lt off (width * count) v⟩
  let E := layerGapDigitsEquiv (2 ^ width) count (Nat.two_pow_pos width)
  have he (i : Fin count) :
      ((E.symm x) i).val = bussBinaryField (off + width * i.val) width v := by
    have hi : width * i.val + width ≤ width * count := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ i.isLt
    change (x.val / (2 ^ width) ^ i.val) % (2 ^ width) = _
    rw [bussBinaryField_skip, ← bussBinaryField_truncate (width * i.val) width (width * count)
      (v / 2 ^ off) hi]
    simp only [bussBinaryField, pow_mul, x]
  have hr : (fun i : Fin count =>
      (⟨bussBinaryField (off + width * i.val) width v,
        bussBinaryField_lt _ _ _⟩ : Fin (2 ^ width))) = E.symm x :=
    funext fun i => Fin.ext (he i).symm
  rw [hr]
  exact congrArg Fin.val (E.apply_symm_apply x)

private theorem dyadicPayload_encode {k q n v : ℕ}
    (hv : dyadicPayloadState k n v < q ∧ ∀ i, dyadicPayloadPosition k n v i < n + 2) :
    let c : HolzerConfig k q n := ⟨⟨_, hv.1⟩, fun i => ⟨_, hv.2 i⟩⟩
    (dyadicConfigEmbedding k q n (.inr (c, dyadicPayloadBuffer k v, dyadicPayloadMode v))).val =
      1 + v := by
  let c : HolzerConfig k q n := ⟨⟨_, hv.1⟩, fun i => ⟨_, hv.2 i⟩⟩
  let a := dyadicPositionBits n
  let high := v / 2 ^ (k + 1)
  have hp : headRadixValue (dyadicPositionCap n)
      (fun i => (c.pos i).castLE (dyadicPositionCap_ge n)) =
        high % (dyadicPositionCap n) ^ k := by
    have hp' : (fun i : Fin k => (c.pos i).castLE (dyadicPositionCap_ge n)) =
        (fun i : Fin k => (⟨bussBinaryField (k + 1 + a * i.val) a v,
          bussBinaryField_lt _ _ _⟩ : Fin (2 ^ a))) := by
      funext i
      exact Fin.ext rfl
    rw [hp']
    change _ = (v / 2 ^ (k + 1)) % (2 ^ a) ^ k
    rw [← pow_mul]
    exact dyadicReassemble v (k + 1) a k
  have hs : c.state.val = high / (dyadicPositionCap n) ^ k := by
    simp [c, dyadicPayloadState, high, dyadicPositionCap, pow_add, pow_mul,
      Nat.div_div_eq_div_mul]
  have hb : headRadixValue 2 (dyadicPayloadBuffer k v) = (v / 2) % 2 ^ k := by
    have hb' : (fun i : Fin k => (⟨bussBinaryField (1 + 1 * i.val) 1 v,
        bussBinaryField_lt _ _ _⟩ : Fin (2 ^ 1))) = dyadicPayloadBuffer k v := by
      funext i
      apply Fin.ext
      change bussBinaryField (1 + 1 * i.val) 1 v = bussBinaryField (1 + i.val) 1 v
      rw [Nat.one_mul]
    have hd := dyadicReassemble v 1 1 k
    rw [hb'] at hd
    change headRadixValue 2 (dyadicPayloadBuffer k v) = (v / 2 ^ 1) % 2 ^ (1 * k) at hd
    rw [Nat.one_mul, pow_one] at hd
    exact hd
  have hm : (dyadicPayloadMode v).val = v % 2 := by simp [dyadicPayloadMode, bussBinaryField]
  have hh : high = (v / 2) / 2 ^ k := by simp [high, pow_succ', Nat.div_div_eq_div_mul]
  have hpair : high % dyadicPositionCap n ^ k +
      dyadicPositionCap n ^ k * (high / dyadicPositionCap n ^ k) = high := by
    rw [Nat.add_comm, Nat.div_add_mod]
  have hlow : v % 2 + 2 * ((v / 2) % 2 ^ k) + (2 ^ k * 2) * high = v := by
    have h₁ := Nat.div_add_mod v 2
    have h₂ := Nat.div_add_mod (v / 2) (2 ^ k)
    rw [← hh] at h₂
    calc
      _ = v % 2 + 2 * (2 ^ k * high + (v / 2) % 2 ^ k) := by ring
      _ = v := by rw [h₂, Nat.add_comm, h₁]
  change (dyadicConfigEmbedding k q n (.inr (c, dyadicPayloadBuffer k v, dyadicPayloadMode v))).val = _
  rw [dyadicConfigEmbedding_live_number, hp, hs, hb, hm, hpair, hlow]

/-- The decoder returns a slot exactly at that slot's encoded row. -/
theorem dyadicConfigDecode_iff {k q n : ℕ} (r : Fin (dyadicConfigWidth k q n))
    (s : LayerGapConfigSlot k q n) :
    dyadicConfigDecode k q n r = some s ↔ dyadicConfigEmbedding k q n s = r := by
  constructor
  · intro h
    unfold dyadicConfigDecode at h
    by_cases hz : r.val = 0
    · rw [ite_eq_left hz] at h
      rw [← Option.some.inj h]
      exact Fin.ext ((dyadicConfigEmbedding_accept k q n).trans hz.symm)
    · rw [ite_eq_right hz] at h
      dsimp only at h
      split at h
      · rename_i hv
        rw [← Option.some.inj h]
        apply Fin.ext
        rw [dyadicPayload_encode hv]
        omega
      · cases h
  · rintro rfl
    exact dyadicConfigDecode_embed s

/-- For decoded rows, a local edge is exactly membership in the
fixed phase's successor list. An invalid row cannot supply an edge. -/
theorem dyadicConfigEdge_decode {k q n : ℕ} (M : HolzerMachine Bool k q) (det : Bool)
    (x : Fin n → Bool) (phase : LayerGapConfigPhase k q)
    (u v : Fin (dyadicConfigWidth k q n)) :
    dyadicConfigEdge (dyadicConfigEmbedding k q n) M det x phase u v = true ↔
      ∃ s t, dyadicConfigDecode k q n u = some s ∧ dyadicConfigDecode k q n v = some t ∧
        t ∈ layerGapActualSuccessors M det x phase s := by
  rw [dyadicConfigEdge_iff]
  constructor
  · intro h
    by_cases hr : ∃ s, dyadicConfigEmbedding k q n s = u
    · obtain ⟨s, rfl⟩ := hr
      rw [dyadicConfigSuccessors_image] at h
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
      exact ⟨s, t, dyadicConfigDecode_embed s, dyadicConfigDecode_embed t, ht⟩
    · rw [dyadicConfigSuccessors_dummy _ _ _ _ _ _ (fun s he => hr ⟨s, he⟩)] at h
      cases h
  · rintro ⟨s, t, hs, ht, h⟩
    rw [← (dyadicConfigDecode_iff u s).mp hs, ← (dyadicConfigDecode_iff v t).mp ht,
      dyadicConfigSuccessors_image]
    exact List.mem_map.mpr ⟨t, h, rfl⟩


end

end Agafonov.Closing.Holzer2
