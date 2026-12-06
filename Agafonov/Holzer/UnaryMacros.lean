module
public import Agafonov.Holzer.UnaryCT
@[expose] public section

/-!
# Counter macros over unary inputs

Clear, fill, transfer, repeated increment, multiply and divide-with-remainder
by a constant, each with a total-correctness specification on counter vectors.
-/

namespace Agafonov.Holzer

open Logspace

theorem det_while {K : ℕ} (i : Fin K) (cond : InputSymbol → Bool) {body : HeadProg K Unit}
    (hb : HeadDet body) : HeadDet (headWhile i cond body) := by
  unfold headWhile
  refine HeadDet.loop () ?_
  intro t
  refine HeadDet.bind (HeadDet.read i) ?_
  intro a
  by_cases h : cond a = true
  · rw [ite_eq_left h]
    exact headSeq_det hb (HeadDet.ret _)
  · rw [ite_eq_right h]
    exact HeadDet.ret _

theorem det_repH {K : ℕ} {P : HeadProg K Unit} (hP : HeadDet P) :
    ∀ n, HeadDet (repH n P)
  | 0 => HeadDet.ret _
  | n + 1 => headSeq_det hP (det_repH hP n)

theorem det_mvH {K : ℕ} (i : Fin K) (d : HolzerDir) : HeadDet (mvH i d) :=
  HeadDet.act _

theorem ct_inc' {K : ℕ} {w : List Bool} (i : Fin K) (c : Fin K → ℕ)
    (h : c i < w.length + 1) :
    CTr w (mvH i .right) c
      (fun _ c' => c' i = c i + 1 ∧ ∀ m, m ≠ i → c' m = c m) :=
  ct_weaken (ct_inc i c h) (fun _ c' hh => by
    subst hh
    exact ⟨by simp, fun m hm => by simp [Function.update_of_ne hm]⟩)

theorem ct_dec' {K : ℕ} {w : List Bool} (i : Fin K) (c : Fin K → ℕ)
    (h : 1 ≤ c i) :
    CTr w (mvH i .left) c
      (fun _ c' => c' i + 1 = c i ∧ ∀ m, m ≠ i → c' m = c m) :=
  ct_weaken (ct_dec i c h) (fun _ c' hh => by
    subst hh
    exact ⟨by simp; omega, fun m hm => by simp [Function.update_of_ne hm]⟩)

/-! ### clear and fill -/

def clrH {K : ℕ} (i : Fin K) : HeadProg K Unit := wNZ i (mvH i .left)

theorem clrH_det {K : ℕ} (i : Fin K) : HeadDet (clrH i) :=
  det_while i _ (det_mvH i _)

theorem ct_clr {K : ℕ} {w : List Bool} (i : Fin K) (c : Fin K → ℕ) :
    CTr w (clrH i) c (fun _ c' => c' i = 0 ∧ ∀ m, m ≠ i → c' m = c m) := by
  refine ct_weaken (ct_wNZ (w := w) i (mvH i .left)
    (fun c' => ∀ m, m ≠ i → c' m = c m) (fun c' => c' i) ?_ c (fun _ _ => rfl)) ?_
  · intro c₁ _ hI hne
    refine ct_weaken (ct_dec' i c₁ (Nat.pos_of_ne_zero hne)) ?_
    intro _ c' ⟨h1, h2⟩
    exact ⟨fun m hm => (h2 m hm).trans (hI m hm), by omega⟩
  · intro _ c' ⟨h1, h2⟩
    exact ⟨h2, h1⟩

def fillH {K : ℕ} (i : Fin K) : HeadProg K Unit := wNN i (mvH i .right)

theorem fillH_det {K : ℕ} (i : Fin K) : HeadDet (fillH i) :=
  det_while i _ (det_mvH i _)

theorem ct_fill {K : ℕ} {w : List Bool} (i : Fin K) (c : Fin K → ℕ)
    (hb : ∀ j, c j ≤ w.length + 1) :
    CTr w (fillH i) c
      (fun _ c' => c' i = w.length + 1 ∧ ∀ m, m ≠ i → c' m = c m) := by
  refine ct_weaken (ct_wNN (w := w) i (mvH i .right)
    (fun c' => c' i ≤ w.length + 1 ∧ ∀ m, m ≠ i → c' m = c m)
    (fun c' => w.length + 1 - c' i) ?_ c ⟨hb i, fun _ _ => rfl⟩) ?_
  · intro c₁ _ ⟨hle, hI⟩ hne
    refine ct_weaken (ct_inc' i c₁ (by omega)) ?_
    intro _ c' ⟨h1, h2⟩
    exact ⟨⟨by omega, fun m hm => (h2 m hm).trans (hI m hm)⟩, by omega⟩
  · intro _ c' ⟨⟨_, h2⟩, h1⟩
    exact ⟨h1, h2⟩

/-! ### transfer -/

def xferH {K : ℕ} (i j : Fin K) : HeadProg K Unit :=
  wNZ i (headSeq (mvH i .left) (mvH j .right))

theorem xferH_det {K : ℕ} (i j : Fin K) : HeadDet (xferH i j) :=
  det_while i _ (headSeq_det (det_mvH _ _) (det_mvH _ _))

theorem ct_xfer {K : ℕ} {w : List Bool} (i j : Fin K) (hij : i ≠ j)
    (c : Fin K → ℕ) (hc : c i + c j ≤ w.length + 1) :
    CTr w (xferH i j) c
      (fun _ c' => c' i = 0 ∧ c' j = c i + c j ∧
        ∀ m, m ≠ i → m ≠ j → c' m = c m) := by
  refine ct_weaken (ct_wNZ (w := w) i (headSeq (mvH i .left) (mvH j .right))
    (fun c' => c' i + c' j = c i + c j ∧ ∀ m, m ≠ i → m ≠ j → c' m = c m)
    (fun c' => c' i) ?_ c ⟨rfl, fun _ _ _ => rfl⟩) ?_
  · intro c₁ _ ⟨hs, hI⟩ hne
    refine ct_seq (A := fun c' => c' i + 1 = c₁ i ∧ c' j = c₁ j ∧
        ∀ m, m ≠ i → c' m = c₁ m)
      (ct_weaken (ct_dec' i c₁ (Nat.pos_of_ne_zero hne)) ?_) ?_
    · intro _ c' ⟨h1, h2⟩
      exact ⟨h1, h2 j (Ne.symm hij), h2⟩
    · intro c' _ ⟨h1, h2, h3⟩
      refine ct_weaken (ct_inc' j c' (by omega)) ?_
      intro _ c'' ⟨g1, g2⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have := g2 i hij
        omega
      · intro m hm1 hm2
        rw [g2 m hm2, h3 m hm1]
        exact hI m hm1 hm2
      · have := g2 i hij
        omega
  · intro _ c' ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h3, by omega, h2⟩

/-! ### repeated increments -/

def incN {K : ℕ} (s : Fin K) (n : ℕ) : HeadProg K Unit := repH n (mvH s .right)

theorem incN_det {K : ℕ} (s : Fin K) (n : ℕ) : HeadDet (incN s n) :=
  det_repH (det_mvH _ _) n

theorem ct_incN {K : ℕ} {w : List Bool} (s : Fin K) :
    ∀ (n : ℕ) (c : Fin K → ℕ), c s + n ≤ w.length + 1 →
      CTr w (incN s n) c
        (fun _ c' => c' s = c s + n ∧ ∀ m, m ≠ s → c' m = c m) := by
  intro n
  induction n with
  | zero =>
    intro c _
    exact ct_ret ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro c hc
    refine ct_seq (A := fun c' => c' s = c s + 1 ∧ ∀ m, m ≠ s → c' m = c m)
      (ct_inc' s c (by omega)) ?_
    intro c' _ ⟨h1, h2⟩
    refine ct_weaken (ih c' (by omega)) ?_
    intro _ c'' ⟨g1, g2⟩
    exact ⟨by omega, fun m hm => (g2 m hm).trans (h2 m hm)⟩

/-- Move head `s` left by `n` positions. -/
def moveLeftSteps {K : ℕ} (s : Fin K) (n : ℕ) : HeadProg K Unit := repH n (mvH s .left)

/-- Repeated left moves are deterministic. -/
theorem decN_det {K : ℕ} (s : Fin K) (n : ℕ) : HeadDet (moveLeftSteps s n) :=
  det_repH (det_mvH _ _) n

/-- Repeated left moves subtract `n` from the head's position and preserve all other positions. -/
theorem ct_decN {K : ℕ} {w : List Bool} (s : Fin K) :
    ∀ (n : ℕ) (c : Fin K → ℕ), n ≤ c s →
      CTr w (moveLeftSteps s n) c
        (fun _ c' => c' s + n = c s ∧ ∀ m, m ≠ s → c' m = c m) := by
  intro n
  induction n with
  | zero =>
    intro c _
    exact ct_ret ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro c hc
    refine ct_seq (A := fun c' => c' s + 1 = c s ∧ ∀ m, m ≠ s → c' m = c m)
      (ct_dec' s c (by omega)) ?_
    intro c' _ ⟨h1, h2⟩
    refine ct_weaken (ih c' (by omega)) ?_
    intro _ c'' ⟨g1, g2⟩
    exact ⟨by omega, fun m hm => (g2 m hm).trans (h2 m hm)⟩

/-! ### multiplication by a constant -/

def mulC {K : ℕ} (d : ℕ) (u s : Fin K) : HeadProg K Unit :=
  headSeq (wNZ u (headSeq (mvH u .left) (incN s d))) (xferH s u)

theorem mulC_det {K : ℕ} (d : ℕ) (u s : Fin K) : HeadDet (mulC d u s) :=
  headSeq_det (det_while u _ (headSeq_det (det_mvH _ _) (incN_det _ _))) (xferH_det _ _)

theorem ct_mul {K : ℕ} {w : List Bool} (d : ℕ) (u s : Fin K) (hus : u ≠ s)
    (c : Fin K → ℕ) (hs : c s = 0) (hx : d * c u ≤ w.length + 1) :
    CTr w (mulC d u s) c
      (fun _ c' => c' u = d * c u ∧ c' s = 0 ∧
        ∀ m, m ≠ u → m ≠ s → c' m = c m) := by
  refine ct_seq (A := fun c' => c' u = 0 ∧ c' s = d * c u ∧
      ∀ m, m ≠ u → m ≠ s → c' m = c m) ?_ ?_
  · refine ct_weaken (ct_wNZ (w := w) u (headSeq (mvH u .left) (incN s d))
      (fun c' => c' s + d * c' u = d * c u ∧ c' u ≤ c u ∧
        ∀ m, m ≠ u → m ≠ s → c' m = c m)
      (fun c' => c' u) ?_ c ⟨by simp [hs], le_rfl, fun _ _ _ => rfl⟩) ?_
    · intro c₁ _ ⟨hs1, hu1, hI⟩ hne
      have hpos : 1 ≤ c₁ u := Nat.pos_of_ne_zero hne
      refine ct_seq (A := fun c' => c' u + 1 = c₁ u ∧ c' s = c₁ s ∧
          ∀ m, m ≠ u → c' m = c₁ m)
        (ct_weaken (ct_dec' u c₁ hpos) ?_) ?_
      · intro _ c' ⟨h1, h2⟩
        exact ⟨h1, h2 s (Ne.symm hus), h2⟩
      · intro c' _ ⟨h1, h2, h3⟩
        have e1 : d * c₁ u = d * c' u + d := by
          rw [← h1]; ring
        refine ct_weaken (ct_incN s d c' (by omega)) ?_
        intro _ c'' ⟨g1, g2⟩
        have hu2 := g2 u hus
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [hu2]
          omega
        · rw [hu2]
          omega
        · intro m hm1 hm2
          rw [g2 m hm2, h3 m hm1]
          exact hI m hm1 hm2
        · rw [hu2]
          omega
    · intro _ c' ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h4, ?_, h3⟩
      rw [h4] at h1
      omega
  · intro c' _ ⟨h1, h2, h3⟩
    refine ct_weaken (ct_xfer s u (Ne.symm hus) c' (by omega)) ?_
    intro _ c'' ⟨g1, g2, g3⟩
    refine ⟨by omega, g1, fun m hm1 hm2 => ?_⟩
    rw [g3 m hm2 hm1]
    exact h3 m hm1 hm2

/-! ### division with remainder by a constant -/

def divBody {K : ℕ} (d : ℕ) (hd : 0 < d) (u s : Fin K) :
    Fin d → HeadProg K (Fin d ⊕ Fin d) :=
  fun r => headBind (.read u) (fun a =>
    if a = .leftEnd then .ret (.inr r)
    else headSeq (mvH u .left)
      (if h : r.val + 1 = d then
        headSeq (mvH s .right) (.ret (.inl ⟨0, hd⟩))
      else .ret (.inl ⟨r.val + 1, by have := r.isLt; omega⟩)))

def divRemC {K : ℕ} (d : ℕ) (hd : 0 < d) (u s : Fin K) : HeadProg K (Fin d) :=
  headBind (.loop inferInstance (divBody d hd u s) ⟨0, hd⟩) (fun r =>
    headSeq (xferH s u) (.ret r))

theorem divBody_det {K : ℕ} (d : ℕ) (hd : 0 < d) (u s : Fin K) (r : Fin d) :
    HeadDet (divBody d hd u s r) := by
  refine HeadDet.bind (HeadDet.read u) ?_
  intro a
  by_cases ha : a = .leftEnd
  · rw [ite_eq_left ha]
    exact HeadDet.ret _
  · rw [ite_eq_right ha]
    refine headSeq_det (det_mvH _ _) ?_
    by_cases h : r.val + 1 = d
    · rw [dite_eq_left h]
      exact headSeq_det (det_mvH _ _) (HeadDet.ret _)
    · rw [dite_eq_right h]
      exact HeadDet.ret _

theorem divRemC_det {K : ℕ} (d : ℕ) (hd : 0 < d) (u s : Fin K) :
    HeadDet (divRemC d hd u s) :=
  HeadDet.bind (HeadDet.loop _ (divBody_det d hd u s))
    (fun _ => headSeq_det (xferH_det _ _) (HeadDet.ret _))

theorem ct_divRem {K : ℕ} {w : List Bool} (d : ℕ) (hd : 0 < d) (u s : Fin K)
    (hus : u ≠ s) (c : Fin K → ℕ) (hs : c s = 0)
    (hx : c u ≤ w.length + 1) :
    CTr w (divRemC d hd u s) c
      (fun r c' => c' u = c u / d ∧ r.val = c u % d ∧ c' s = 0 ∧
        ∀ m, m ≠ u → m ≠ s → c' m = c m) := by
  refine ct_bind (A := fun r c' => c' u = 0 ∧ c u = d * c' s + r.val ∧
      ∀ m, m ≠ u → m ≠ s → c' m = c m) ?_ ?_
  · refine ct_loop (σ := Fin d) (ρ := Fin d) (divBody d hd u s)
      (fun r c' => c u = c' u + d * c' s + r.val ∧
        ∀ m, m ≠ u → m ≠ s → c' m = c m)
      (fun _ c' => c' u)
      (fun r c' => c' u = 0 ∧ c u = d * c' s + r.val ∧
        ∀ m, m ≠ u → m ≠ s → c' m = c m) ?_ ⟨0, hd⟩ c
      ⟨by simp [hs], fun _ _ _ => rfl⟩
    intro r c₁ _ ⟨hI1, hI2⟩
    unfold divBody
    refine ct_bind (ct_read u c₁) ?_
    rintro a c' _ ⟨h1, h2, h3⟩
    subst h1
    by_cases ha : a = .leftEnd
    · rw [ite_eq_left ha]
      have hz := h2.mp ha
      refine ct_ret ?_
      exact ⟨hz, by omega, hI2⟩
    · rw [ite_eq_right ha]
      have hnz : 1 ≤ c' u := Nat.pos_of_ne_zero (fun h => ha (h2.mpr h))
      have hrd := r.isLt
      refine ct_seq (A := fun c'' => c'' u + 1 = c' u ∧ c'' s = c' s ∧
          ∀ m, m ≠ u → c'' m = c' m)
        (ct_weaken (ct_dec' u c' hnz) ?_) ?_
      · intro _ c'' ⟨g1, g2⟩
        exact ⟨g1, g2 s (Ne.symm hus), g2⟩
      · intro c'' _ ⟨g1, g2, g3⟩
        by_cases h : r.val + 1 = d
        · rw [dite_eq_left h]
          have e1 : c' s ≤ d * c' s := Nat.le_mul_of_pos_left _ hd
          have e2 : d * (c' s + 1) = d * c' s + d := by ring
          have e3 : c u ≤ w.length + 1 := hx
          refine ct_seq (A := fun c''' => c''' s = c'' s + 1 ∧
              ∀ m, m ≠ s → c''' m = c'' m)
            (ct_inc' s c'' (by omega)) ?_
          intro c''' _ ⟨k1, k2⟩
          have k3 := k2 u hus
          refine ct_ret ?_
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · show c u = c''' u + d * c''' s + 0
            have hs3 : c''' s = c' s + 1 := by omega
            rw [hs3, e2]
            omega
          · intro m hm1 hm2
            rw [k2 m hm2, g3 m hm1]
            exact hI2 m hm1 hm2
          · omega
        · rw [dite_eq_right h]
          refine ct_ret ?_
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · show c u = c'' u + d * c'' s + (r.val + 1)
            rw [g2]
            omega
          · intro m hm1 hm2
            rw [g3 m hm1]
            exact hI2 m hm1 hm2
          · omega
  · intro r c' hb hq
    obtain ⟨h1, h2, h3⟩ := hq
    have e0 : c' s ≤ d * c' s := Nat.le_mul_of_pos_left _ hd
    refine ct_seq (A := fun c'' => c'' u = c' s ∧ c'' s = 0 ∧
        ∀ m, m ≠ u → m ≠ s → c'' m = c' m)
      (ct_weaken (ct_xfer s u (Ne.symm hus) c' (by omega)) ?_) ?_
    · intro _ c'' ⟨g1, g2, g3⟩
      exact ⟨by omega, g1, fun m hm1 hm2 => g3 m hm2 hm1⟩
    · intro c'' _ ⟨g1, g2, g3⟩
      have hr := r.isLt
      have := (Nat.div_mod_unique hd).mpr (⟨by omega, hr⟩ :
        r.val + d * c' s = c u ∧ r.val < d)
      refine ct_ret ⟨?_, ?_, g2, fun m hm1 hm2 => ?_⟩
      · rw [g1]; exact this.1.symm
      · exact this.2.symm
      · rw [g3 m hm1 hm2]
        exact h3 m hm1 hm2

end Agafonov.Holzer
