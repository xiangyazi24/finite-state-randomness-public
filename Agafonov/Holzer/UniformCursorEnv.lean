module
public import Agafonov.Holzer.UniformCursorPath
@[expose] public section

/-!
# The concrete numerical environment of a stream and the digit bounds of the scan

Holzer (2002), Theorem 8. The environment of the cursor decoder is defined from
the descriptors of a stream; it matches the frozen leaf templates. Along the
address scan every field of the cursor and the power-of-two marker stay below a
radix that is a polynomial in the length and the address.
-/

namespace Agafonov.Holzer

noncomputable section

/-- Decode a map code on a number below the width; zero elsewhere. -/
def decN (b c s : ℕ) : ℕ :=
  if h : s < b then (if c < b ^ b then (cwMapDecodeNat b c ⟨s, h⟩).val else 0) else 0

/-- Numerical form of a leaf template. -/
def leafN (S : CWStreamSpec) (n a len s r : ℕ) : CurN :=
  if len = 0 ∨ ¬ a < S.depth n then
    ⟨0, if r = s then 1 else 0, 0, 0, 0, 0, 0⟩
  else if (S.descriptor n a).1 = 0 then
    ⟨0, if r = decN S.b (S.descriptor n a).2.2.1 s then 1 else 0, 0, 0, 0, 0, 0⟩
  else
    ⟨5, (S.descriptor n a).2.1, if r = decN S.b (S.descriptor n a).2.2.1 s then 1 else 0,
      if r = decN S.b (S.descriptor n a).2.2.2 s then 1 else 0, 0, 0, 0⟩

/-- The acceptance table as a numerical function. -/
def accN (S : CWStreamSpec) (u : ℕ) : ℕ :=
  if h : u < S.b then (decide ((⟨u, h⟩ : Fin S.b) ∈ S.accepting)).toNat else 0

/-- The numerical environment of a stream at length `n`. -/
def streamEnv (S : CWStreamSpec) (n : ℕ) : CurEnv where
  b := S.b
  dep := S.depth n
  hgt := Nat.log 2 (S.depth n) + 1
  st := S.start.val
  acc := accN S
  leaf := leafN S n

theorem decN_fin (S : CWStreamSpec) (c : ℕ) (hc : c < S.b ^ S.b) (s : Fin S.b) :
    decN S.b c s.val = (cwMapDecodeNat S.b c s).val := by
  unfold decN
  rw [dite_eq_left s.isLt, ite_eq_left hc]

theorem leaf_match (S : CWStreamSpec) (n a len : ℕ) (s r : Fin S.b) :
    CurMatch (b := S.b) (n := n) (CWFormulaCursor.atom (cwLeafAtom S n a len s r))
      (leafN S n a len s.val r.val) := by
  by_cases h0 : len = 0
  · have e : cwLeafAtom S n a len s r = .constant (decide (r = s)) := by
      simp [cwLeafAtom, h0]
    rw [e]
    have e2 : leafN S n a len s.val r.val = ⟨0, if r.val = s.val then 1 else 0, 0, 0, 0, 0, 0⟩ := by
      simp [leafN, h0]
    rw [e2]
    refine ⟨rfl, ?_⟩
    by_cases h : r = s <;> simp [h, Fin.val_inj]
  · by_cases ht : a < S.depth n
    · have hinst : cwStreamInstruction S n a = cwStreamDecodeDescriptor S n a :=
        ite_eq_left ht
      obtain h | h := S.descriptor_valid n a ht
      · rcases h with ⟨htag, _, _, hB⟩
        have hd : cwStreamDecodeDescriptor S n a =
            .constMap (cwMapDecodeNat S.b (S.descriptor n a).2.2.1) := by
          unfold cwStreamDecodeDescriptor
          simp [htag]
        have e : cwLeafAtom S n a len s r =
            .constant (decide (r = cwMapDecodeNat S.b (S.descriptor n a).2.2.1 s)) := by
          unfold cwLeafAtom
          rw [ite_eq_right h0, hinst, hd]
        rw [e]
        have e2 : leafN S n a len s.val r.val =
            ⟨0, if r.val = decN S.b (S.descriptor n a).2.2.1 s.val then 1 else 0, 0, 0, 0, 0, 0⟩ := by
          simp [leafN, h0, ht, htag]
        rw [e2]
        refine ⟨rfl, ?_⟩
        by_cases h : r = cwMapDecodeNat S.b (S.descriptor n a).2.2.1 s <;>
          simp [decN_fin S _ hB, h, Fin.val_inj]
      · rcases h with ⟨htag, haddr, hz, ho⟩
        have hd : cwStreamDecodeDescriptor S n a =
            .queryMap ⟨(S.descriptor n a).2.1, haddr⟩
              (cwMapDecodeNat S.b (S.descriptor n a).2.2.1)
              (cwMapDecodeNat S.b (S.descriptor n a).2.2.2) := by
          unfold cwStreamDecodeDescriptor
          simp [htag, haddr]
        have e : cwLeafAtom S n a len s r =
            .queryTest ⟨(S.descriptor n a).2.1, haddr⟩
              (decide (r = cwMapDecodeNat S.b (S.descriptor n a).2.2.1 s))
              (decide (r = cwMapDecodeNat S.b (S.descriptor n a).2.2.2 s)) := by
          unfold cwLeafAtom
          rw [ite_eq_right h0, hinst, hd]
        rw [e]
        have e2 : leafN S n a len s.val r.val =
            ⟨5, (S.descriptor n a).2.1,
              if r.val = decN S.b (S.descriptor n a).2.2.1 s.val then 1 else 0,
              if r.val = decN S.b (S.descriptor n a).2.2.2 s.val then 1 else 0, 0, 0, 0⟩ := by
          simp [leafN, h0, ht, htag]
        rw [e2]
        refine ⟨rfl, rfl, ?_, ?_⟩
        · by_cases h : r = cwMapDecodeNat S.b (S.descriptor n a).2.2.1 s <;>
            simp [decN_fin S _ hz, h, Fin.val_inj]
        · by_cases h : r = cwMapDecodeNat S.b (S.descriptor n a).2.2.2 s <;>
            simp [decN_fin S _ ho, h, Fin.val_inj]
    · have hinst : cwStreamInstruction S n a = .constMap id := ite_eq_right ht
      have e : cwLeafAtom S n a len s r = .constant (decide (r = s)) := by
        simp [cwLeafAtom, h0, hinst]
      rw [e]
      have e2 : leafN S n a len s.val r.val = ⟨0, if r.val = s.val then 1 else 0, 0, 0, 0, 0, 0⟩ := by
        simp [leafN, ht]
      rw [e2]
      refine ⟨rfl, ?_⟩
      by_cases h : r = s <;> simp [h, Fin.val_inj]

theorem streamEnv_ok (S : CWStreamSpec) (n : ℕ) : CurEnvOk S n (streamEnv S n) where
  b_eq := rfl
  dep_eq := rfl
  hgt_eq := rfl
  st_eq := rfl
  acc_eq := fun r => by simp [streamEnv, accN, r.isLt]
  leaf_eq := fun a len s r => leaf_match S n a len s r

/-- Numerical bounds on the fields of a cursor description. -/
structure NumOK (M dep : ℕ) (x : CurN) : Prop where
  kd : x.kd ≤ 10
  ua : x.ua ≤ M
  ub : x.ub ≤ M
  uc : x.uc ≤ M
  ud : x.ud ≤ M
  ue : x.ue ≤ M
  uf : x.uf ≤ M
  ab : (x.kd = 8 ∨ x.kd = 9) → x.ub + x.uc ≤ dep

/-- Numerical bounds on the data of an environment. -/
structure EnvBnd (M : ℕ) (E : CurEnv) : Prop where
  M11 : 11 ≤ M
  b : E.b ≤ M
  dep : E.dep ≤ M
  hgt : E.hgt ≤ M
  st : E.st ≤ M
  acc : ∀ u, E.acc u ≤ 1
  leaf : ∀ a len s r, NumOK M E.dep (E.leaf a len s r) ∧ (E.leaf a len s r).kd ≤ 5

/-- The common bound of all fields at length `n`. -/
def curBound (S : CWStreamSpec) (n : ℕ) : ℕ := n + S.b + S.depth n + 11

theorem streamEnv_bnd (S : CWStreamSpec) (n : ℕ) : EnvBnd (curBound S n) (streamEnv S n) := by
  refine ⟨by unfold curBound; omega, by simp [streamEnv, curBound]; omega,
    by simp [streamEnv, curBound]; omega, ?_, ?_, ?_, ?_⟩
  · have := Nat.log_le_self 2 (S.depth n)
    simp only [streamEnv, curBound]
    omega
  · have := S.start.isLt
    simp only [streamEnv, curBound]
    omega
  · intro u
    by_cases hu : u < S.b
    · simp only [streamEnv, accN, dite_eq_left hu]
      exact Bool.toNat_le _
    · simp [streamEnv, accN, hu]
  · intro a len s r
    simp only [streamEnv]
    unfold leafN
    by_cases h1 : len = 0 ∨ ¬ a < S.depth n
    · rw [ite_eq_left h1]
      have hbit : (if r = s then (1 : ℕ) else 0) ≤ 1 := by split <;> omega
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [curBound]
      omega
    · rw [ite_eq_right h1]
      have ht : a < S.depth n := by omega
      by_cases h2 : (S.descriptor n a).1 = 0
      · rw [ite_eq_left h2]
        have hbit : (if r = decN S.b (S.descriptor n a).2.2.1 s then (1 : ℕ) else 0) ≤ 1 := by
          split <;> omega
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [curBound]
        omega
      · rw [ite_eq_right h2]
        obtain h | h := S.descriptor_valid n a ht
        · exact absurd h.1 h2
        · have hadr := h.2.1
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> simp [curBound] <;> (try split_ifs) <;> omega

end

end Agafonov.Holzer
