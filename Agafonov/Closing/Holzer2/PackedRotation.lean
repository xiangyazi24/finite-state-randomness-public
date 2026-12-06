module
public import Agafonov.Holzer.UnaryDigits
@[expose] public section

/-!
# Circular digit shifts on a unary tape

Monien, *Two-way multihead automata over a one-letter alphabet*, Lemma 4.
A scratch head at a known marker suffices to rotate one group of bits in
the packed high coordinates. Groups reserve a bit for the end of a scan.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

/-- Load the real word length into one coordinate (Monien, Lemma 4). -/
def lengthH {K : ℕ} (s : Fin K) : HeadProg K Unit :=
  headSeq (fillH s) (mvH s .left)

/-- Loading the input length preserves all other head coordinates. -/
theorem ct_lengthH {K : ℕ} {w : List Bool} (s : Fin K) (c : Fin K → ℕ) :
    CTr w (lengthH s) c
      (fun _ z => z s = w.length ∧ ∀ i, i ≠ s → z i = c i) := by
  refine ct_seq (ct_fill' s c) ?_
  intro v _ ⟨hs, hf⟩
  refine ct_weaken (ct_dec' s v (by omega)) ?_
  intro _ z ⟨he, hf'⟩
  exact ⟨by omega, fun i hi => (hf' i hi).trans (hf i hi)⟩

def addHighLoop {K : ℕ} (B : ℕ) (u s : Fin K) (d : ℕ) : HeadProg K Unit :=
  wNZ s (headSeq (moveLeftSteps s B) (incN u d))

private theorem ct_addHighLoop {K : ℕ} {w : List Bool} {B M : ℕ}
    (hB : 0 < B) (u s : Fin K) (hus : u ≠ s) (d : ℕ)
    (c : Fin K → ℕ) (hs : c s = B * M) (hu : c u + d * M ≤ w.length + 1) :
    CTr w (addHighLoop B u s d) c
      (fun _ z => z u = c u + d * M ∧ z s = 0 ∧
        ∀ i, i ≠ u → i ≠ s → z i = c i) := by
  let I (v : Fin K → ℕ) :=
    (∃ m, m ≤ M ∧ v s = B * m ∧ v u + d * m = c u + d * M) ∧
      ∀ i, i ≠ u → i ≠ s → v i = c i
  refine ct_weaken (ct_wNZ s _ I (fun v => v s) ?_ c
    ⟨⟨M, le_rfl, hs, rfl⟩, fun _ _ _ => rfl⟩) ?_
  · intro v _ ⟨⟨m, hm, hvs, hvu⟩, hvf⟩ hne
    have hmpos : 0 < m := by
      by_contra h
      rw [show m = 0 by omega, Nat.mul_zero] at hvs
      exact hne hvs
    have hB' : B ≤ v s := hvs ▸ Nat.le_mul_of_pos_right _ hmpos
    have hm' : (m - 1).succ = m := by omega
    have hd : d * (m - 1) + d = d * m := by rw [← Nat.mul_succ, hm']
    have hb : B * (m - 1) + B = B * m := by rw [← Nat.mul_succ, hm']
    refine ct_seq (ct_decN s B v hB') ?_
    intro x _ ⟨hxs, hxf⟩
    have hxu := hxf u hus
    refine ct_weaken (ct_incN u d x (by omega)) ?_
    intro _ z ⟨hzu, hzf⟩
    have hzs := hzf s hus.symm
    refine ⟨⟨⟨m - 1, by omega, by omega, by omega⟩, ?_⟩, by omega⟩
    intro i hiu his
    exact (hzf i hiu).trans ((hxf i his).trans (hvf i hiu his))
  · intro _ z ⟨⟨⟨m, _, hzs, hzu⟩, hf⟩, h0⟩
    have hm : m = 0 := by
      by_contra h
      have hp := Nat.mul_pos hB (Nat.pos_of_ne_zero h)
      omega
    exact ⟨by simpa [hm] using hzu, h0, hf⟩

/-- Append a group at the high end, using the word length as capacity
(Monien, Lemma 4). -/
def appendGroup {K : ℕ} (B : ℕ) (u s : Fin K) (digit : ℕ) : HeadProg K Unit :=
  headSeq (lengthH s) (addHighLoop B u s digit)

/-- Appending a group adds the highest place value times the digit and
leaves the scratch coordinate at zero (Monien, Lemma 4). -/
theorem ct_appendGroup {K : ℕ} {w : List Bool} {B M : ℕ}
    (hB : 0 < B) (hN : w.length = B * M) (u s : Fin K) (hus : u ≠ s) (d : ℕ)
    (c : Fin K → ℕ) (hu : c u + d * M ≤ w.length + 1) :
    CTr w (appendGroup B u s d) c
      (fun _ z => z u = c u + d * M ∧ z s = 0 ∧
        ∀ i, i ≠ u → i ≠ s → z i = c i) := by
  refine ct_seq (ct_lengthH s c) ?_
  intro v _ ⟨hvs, hvf⟩
  have hvu := hvf u hus
  refine ct_weaken (ct_addHighLoop hB u s hus d v (hvs.trans hN) (by rw [hvu]; exact hu)) ?_
  intro _ z ⟨hzu, hzs, hzf⟩
  exact ⟨by rw [hzu, hvu], hzs, fun i hiu his => (hzf i hiu his).trans (hvf i his)⟩

/-- The value of a little-endian sequence of groups (Monien, Lemma 4). -/
def packedGroups {B : ℕ} (digits : List (Fin B)) : ℕ :=
  digits.foldr (fun d x => d.val + B * x) 0

@[simp] private theorem packedGroups_nil {B : ℕ} : packedGroups ([] : List (Fin B)) = 0 := rfl

@[simp] private theorem packedGroups_cons {B : ℕ} (d : Fin B) (ds : List (Fin B)) :
    packedGroups (d :: ds) = d.val + B * packedGroups ds := rfl

/-- Every sequence of groups fits its stated capacity (Monien, Lemma 4). -/
theorem packedGroups_lt {B : ℕ} (ds : List (Fin B)) :
    packedGroups ds < B ^ ds.length := by
  induction ds with
  | nil => simp
  | cons d rest ih =>
    have h := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ih)
    have hd := d.isLt
    simp only [packedGroups_cons, List.length_cons, pow_succ', Nat.mul_succ] at h ⊢
    omega

/-- Concatenation shifts the appended groups by the length of the first
sequence (Monien, Lemma 4). -/
theorem packedGroups_append {B : ℕ} (ds es : List (Fin B)) :
    packedGroups (ds ++ es) = packedGroups ds + B ^ ds.length * packedGroups es := by
  induction ds with
  | nil => simp
  | cons d rest ih =>
    simp only [List.cons_append, packedGroups_cons, List.length_cons, pow_succ', ih]
    ring

/-- Rotate one group to the high end after updating it and the control
(Monien, Lemma 4). -/
def rotateGroup {K B : ℕ} {σ : Type}
    (hB : 0 < B) (u s : Fin K) (update : Fin B → Fin B × σ) : HeadProg K (Fin B × σ) :=
  headBind (divRemC B hB u s) fun d =>
    headSeq (appendGroup B u s (update d).1.val) (.ret (d, (update d).2))

/-- The exact counter and finite-control effect of one group rotation
(Monien, Lemma 4). -/
theorem ct_rotateGroup {K B : ℕ} {σ : Type} {w : List Bool}
    (hB : 0 < B) (u s : Fin K) (hus : u ≠ s) (update : Fin B → Fin B × σ)
    (d : Fin B) (ds : List (Fin B)) (hN : w.length = B ^ (ds.length + 1))
    (c : Fin K → ℕ) (hu : c u = packedGroups (d :: ds)) (hs : c s = 0) :
    CTr w (rotateGroup hB u s update) c
      (fun o z => o = (d, (update d).2) ∧ z u = packedGroups (ds ++ [(update d).1]) ∧
        z s = 0 ∧ ∀ i, i ≠ u → i ≠ s → z i = c i) := by
  have hcap := packedGroups_lt (d :: ds)
  have hcu : c u ≤ w.length + 1 := by rw [hu, hN]; exact hcap.le.trans (Nat.le_succ _)
  have hdiv : c u / B = packedGroups ds := by
    rw [hu, packedGroups_cons, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt d.isLt, Nat.zero_add]
  have hmod : c u % B = d.val := by
    rw [hu, packedGroups_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]
  have hN' : w.length = B * B ^ ds.length := by rw [hN, pow_succ']
  have he : packedGroups (ds ++ [(update d).1]) =
      packedGroups ds + (update d).1.val * B ^ ds.length := by
    rw [packedGroups_append]
    simp only [packedGroups_cons, packedGroups_nil, Nat.mul_zero, Nat.add_zero]
    rw [Nat.mul_comm ((update d).1.val)]
  have hbound : packedGroups (ds ++ [(update d).1]) < w.length := by
    rw [hN, ← show (ds ++ [(update d).1]).length = ds.length + 1 by simp]
    exact packedGroups_lt _
  unfold rotateGroup
  refine ct_bind (ct_divRem B hB u s hus c hs hcu) ?_
  intro a v _ ⟨hvu, ha, _, hvf⟩
  have had : a = d := Fin.ext (ha.trans hmod)
  subst a
  refine ct_seq (ct_appendGroup hB hN' u s hus (update d).1.val v ?_) ?_
  · rw [hvu, hdiv, ← he]
    omega
  · intro z _ ⟨hzu, hzs, hzf⟩
    refine ct_ret ⟨rfl, ?_, hzs, fun i hiu his => (hzf i hiu his).trans (hvf i hiu his)⟩
    rw [hzu, hvu, hdiv, he]


end Agafonov.Closing.Holzer2
