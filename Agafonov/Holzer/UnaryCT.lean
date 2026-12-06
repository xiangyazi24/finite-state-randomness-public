module
public import Agafonov.Holzer.UnaryPow2
@[expose] public section

/-!
# Counter-vector Hoare triples for structured head programs

Over a unary input the heads of a structured program are counters in
`[0, N]` with `N = w.length + 1`.  `CTr w P c Q` states that `P`, started with
counter vector `c`, terminates and every returned result satisfies `Q`.
-/

namespace Agafonov.Holzer

open Logspace

/-- Counter vector of a head position. -/
def cvOf {K n : ℕ} (u : HeadPos K n) : Fin K → ℕ := fun i => (u i).val

theorem cvOf_le {K n : ℕ} (u : HeadPos K n) (i : Fin K) : cvOf u i ≤ n + 1 :=
  Nat.lt_succ_iff.mp (u i).isLt

/-- Total correctness triple on counter vectors. -/
def CTr {K : ℕ} {ρ : Type} (w : List Bool) (P : HeadProg K ρ) (c : Fin K → ℕ)
    (Q : ρ → (Fin K → ℕ) → Prop) : Prop :=
  ∀ u : HeadPos K w.length, cvOf u = c →
    TransferReturns w P u (fun r v => Q r (cvOf v))

theorem ct_ret {K : ℕ} {ρ : Type} {w : List Bool} {c : Fin K → ℕ} {r : ρ}
    {Q : ρ → (Fin K → ℕ) → Prop} (h : Q r c) : CTr w (.ret r) c Q := by
  intro u hu
  apply transfer_returns_ret
  rw [hu]
  exact h

theorem ct_bind {K : ℕ} {σ ρ : Type} [Fintype σ] {w : List Bool} {c : Fin K → ℕ}
    {P : HeadProg K σ} {f : σ → HeadProg K ρ} {A : σ → (Fin K → ℕ) → Prop}
    {Q : ρ → (Fin K → ℕ) → Prop}
    (hp : CTr w P c A)
    (hf : ∀ s c', (∀ i, c' i ≤ w.length + 1) → A s c' → CTr w (f s) c' Q) :
    CTr w (headBind P f) c Q := by
  intro u hu
  refine transfer_returns_bind (A := fun s v => A s (cvOf v)) (hp u hu) ?_
  intro s v hv
  exact hf s (cvOf v) (cvOf_le v) hv v rfl

theorem ct_weaken {K : ℕ} {ρ : Type} {w : List Bool} {c : Fin K → ℕ}
    {P : HeadProg K ρ} {A Q : ρ → (Fin K → ℕ) → Prop}
    (h : CTr w P c A) (hq : ∀ r c', A r c' → Q r c') : CTr w P c Q := by
  intro u hu
  exact transfer_returns_weaken (h u hu) (fun r v hv => hq _ _ hv)

theorem ct_seq {K : ℕ} {ρ : Type} {w : List Bool} {c : Fin K → ℕ}
    {P : HeadProg K Unit} {R : HeadProg K ρ} {A : (Fin K → ℕ) → Prop}
    {Q : ρ → (Fin K → ℕ) → Prop}
    (hp : CTr w P c (fun _ => A))
    (hr : ∀ c', (∀ i, c' i ≤ w.length + 1) → A c' → CTr w R c' Q) :
    CTr w (headSeq P R) c Q :=
  ct_bind hp (fun _ c' hb ha => hr c' hb ha)

theorem ct_cond {K : ℕ} {ρ : Type} {w : List Bool} {c : Fin K → ℕ} (b : Bool)
    {P R : HeadProg K ρ} {Q : ρ → (Fin K → ℕ) → Prop}
    (hP : b = true → CTr w P c Q) (hR : b = false → CTr w R c Q) :
    CTr w (cond b P R) c Q := by
  cases b
  · exact hR rfl
  · exact hP rfl

theorem ct_loop {K : ℕ} {σ ρ : Type} [Fintype σ] {w : List Bool}
    (body : σ → HeadProg K (σ ⊕ ρ))
    (I : σ → (Fin K → ℕ) → Prop) (μ : σ → (Fin K → ℕ) → ℕ)
    (Q : ρ → (Fin K → ℕ) → Prop)
    (hbody : ∀ s c, (∀ i, c i ≤ w.length + 1) → I s c →
      CTr w (body s) c (fun o c' => match o with
        | .inl t => I t c' ∧ μ t c' < μ s c
        | .inr r => Q r c'))
    (s : σ) (c : Fin K → ℕ) (hc : I s c) :
    CTr w (.loop inferInstance body s) c Q := by
  intro u hu
  refine transfer_returns_loop body (fun s u => I s (cvOf u))
    (fun s u => μ s (cvOf u)) (fun r v => Q r (cvOf v)) ?_ s u (hu ▸ hc)
  intro s u hI
  exact hbody s (cvOf u) (cvOf_le u) hI u rfl

theorem ct_read {K : ℕ} {w : List Bool} (i : Fin K) (c : Fin K → ℕ) :
    CTr w (.read i) c (fun a c' => c' = c ∧ (a = .leftEnd ↔ c i = 0) ∧
      (a = .rightEnd ↔ c i = w.length + 1)) := by
  intro u hu
  have e : c i = (u i).val := by rw [← hu]; rfl
  apply tr_read
  refine ⟨hu, ?_, ?_⟩
  · rw [headMark_left_iff, e]
  · rw [headMark_right_iff, e]

theorem ct_inc {K : ℕ} {w : List Bool} (i : Fin K) (c : Fin K → ℕ)
    (h : c i < w.length + 1) :
    CTr w (mvH i .right) c (fun _ c' => c' = Function.update c i (c i + 1)) := by
  intro u hu
  have e : c i = (u i).val := by rw [← hu]; rfl
  apply tr_right i u (by omega)
  intro v h1 h2
  show cvOf v = Function.update c i (c i + 1)
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    change (v j).val = c j + 1
    omega
  · rw [Function.update_of_ne hj]
    rw [← hu]
    change (v j).val = (u j).val
    rw [h2 j hj]

theorem ct_dec {K : ℕ} {w : List Bool} (i : Fin K) (c : Fin K → ℕ)
    (h : 1 ≤ c i) :
    CTr w (mvH i .left) c (fun _ c' => c' = Function.update c i (c i - 1)) := by
  intro u hu
  have e : c i = (u i).val := by rw [← hu]; rfl
  apply tr_left i u (by omega)
  intro v h1 h2
  show cvOf v = Function.update c i (c i - 1)
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    change (v j).val = c j - 1
    omega
  · rw [Function.update_of_ne hj]
    rw [← hu]
    change (v j).val = (u j).val
    rw [h2 j hj]

/-- Loop while counter `i` is nonzero. -/
abbrev wNZ {K : ℕ} (i : Fin K) (body : HeadProg K Unit) : HeadProg K Unit :=
  headWhile i (fun a => decide (a ≠ .leftEnd)) body

/-- Loop while counter `i` is below `N`. -/
abbrev wNN {K : ℕ} (i : Fin K) (body : HeadProg K Unit) : HeadProg K Unit :=
  headWhile i (fun a => decide (a ≠ .rightEnd)) body

theorem ct_wNZ {K : ℕ} {w : List Bool} (i : Fin K) (body : HeadProg K Unit)
    (I : (Fin K → ℕ) → Prop) (μ : (Fin K → ℕ) → ℕ)
    (hbody : ∀ c, (∀ j, c j ≤ w.length + 1) → I c → c i ≠ 0 →
      CTr w body c (fun _ c' => I c' ∧ μ c' < μ c))
    (c : Fin K → ℕ) (hc : I c) :
    CTr w (wNZ i body) c (fun _ c' => I c' ∧ c' i = 0) := by
  refine ct_loop (σ := Unit) (ρ := Unit) _ (fun _ c => I c) (fun _ c => μ c)
    (fun _ c' => I c' ∧ c' i = 0) ?_ () c hc
  intro s c hb hI
  refine ct_bind (ct_read i c) ?_
  rintro a c' _ ⟨h1, h2, h3⟩
  subst h1
  by_cases ha : a = .leftEnd
  · have hz : c' i = 0 := h2.mp ha
    have : ¬ (decide (a ≠ InputSymbol.leftEnd) = true) := by simp [ha]
    rw [ite_eq_right this]
    exact ct_ret ⟨hI, hz⟩
  · have hz : c' i ≠ 0 := fun h => ha (h2.mpr h)
    have : decide (a ≠ InputSymbol.leftEnd) = true := by simp [ha]
    rw [ite_eq_left this]
    refine ct_seq (hbody c' hb hI hz) ?_
    intro c'' _ hh
    exact ct_ret hh

theorem ct_wNN {K : ℕ} {w : List Bool} (i : Fin K) (body : HeadProg K Unit)
    (I : (Fin K → ℕ) → Prop) (μ : (Fin K → ℕ) → ℕ)
    (hbody : ∀ c, (∀ j, c j ≤ w.length + 1) → I c → c i ≠ w.length + 1 →
      CTr w body c (fun _ c' => I c' ∧ μ c' < μ c))
    (c : Fin K → ℕ) (hc : I c) :
    CTr w (wNN i body) c (fun _ c' => I c' ∧ c' i = w.length + 1) := by
  refine ct_loop (σ := Unit) (ρ := Unit) _ (fun _ c => I c) (fun _ c => μ c)
    (fun _ c' => I c' ∧ c' i = w.length + 1) ?_ () c hc
  intro s c hb hI
  refine ct_bind (ct_read i c) ?_
  rintro a c' _ ⟨h1, h2, h3⟩
  subst h1
  by_cases ha : a = .rightEnd
  · have hz : c' i = w.length + 1 := h3.mp ha
    have : ¬ (decide (a ≠ InputSymbol.rightEnd) = true) := by simp [ha]
    rw [ite_eq_right this]
    exact ct_ret ⟨hI, hz⟩
  · have hz : c' i ≠ w.length + 1 := fun h => ha (h3.mpr h)
    have : decide (a ≠ InputSymbol.rightEnd) = true := by simp [ha]
    rw [ite_eq_left this]
    refine ct_seq (hbody c' hb hI hz) ?_
    intro c'' _ hh
    exact ct_ret hh

/-- Repeat a program `n` times. -/
def repH {K : ℕ} : ℕ → HeadProg K Unit → HeadProg K Unit
  | 0, _ => .ret ()
  | n + 1, P => headSeq P (repH n P)

theorem ct_rep {K : ℕ} {w : List Bool} (P : HeadProg K Unit)
    (I : (Fin K → ℕ) → Prop) (f : (Fin K → ℕ) → (Fin K → ℕ))
    (hP : ∀ c, I c →
      CTr w P c (fun _ c' => c' = f c ∧ I (f c))) :
    ∀ (n : ℕ) (c : Fin K → ℕ), I c →
      CTr w (repH n P) c (fun _ c' => c' = f^[n] c ∧ I (f^[n] c)) := by
  intro n
  induction n with
  | zero =>
    intro c hc
    exact ct_ret ⟨rfl, hc⟩
  | succ n ih =>
    intro c hc
    refine ct_seq (A := fun c' => c' = f c ∧ I (f c)) ?_ ?_
    · exact ct_weaken (hP c hc) (fun _ c' h => h)
    · rintro c' _ ⟨rfl, h⟩
      have := ih (f c) h
      rw [Function.iterate_succ_apply]
      exact this

end Agafonov.Holzer
