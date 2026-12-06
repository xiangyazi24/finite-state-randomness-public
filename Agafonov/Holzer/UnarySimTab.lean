module
public import Agafonov.Holzer.UnaryHit
@[expose] public section

/-!
# Pure table machines and the all-interior jump

`Tab k` is a deterministic `k`-head table (states are naturals `< q`), views are
`0 = left marker, 1 = letter, 2 = right marker`, moves `0 = left, 1 = stay, 2 = right`.
-/

namespace Agafonov.Holzer.Sim

open Agafonov.Holzer.Hit

structure Tab (k : ℕ) where
  q : ℕ
  act : ℕ → (Fin k → Fin 3) → Option (ℕ × (Fin k → Fin 3))
  fin : ℕ → Bool

variable {k : ℕ}

def vw (N x : ℕ) : Fin 3 := if x = 0 then 0 else if x = N then 2 else 1

def Legal (N : ℕ) (m : Fin k → Fin 3) (x : Fin k → ℕ) : Prop :=
  ∀ i, (m i = 0 → x i ≠ 0) ∧ (m i = 2 → x i ≠ N)

instance (N : ℕ) (m : Fin k → Fin 3) (x : Fin k → ℕ) : Decidable (Legal N m x) := by
  unfold Legal; infer_instance

def mvp (m : Fin 3) (x : ℕ) : ℕ := x + m.val - 1

abbrev Cfg (k : ℕ) := ℕ × (Fin k → ℕ)

def stepS (N : ℕ) (t : Tab k) (c : Cfg k) : Option (Cfg k) :=
  match t.act c.1 (fun i => vw N (c.2 i)) with
  | none => none
  | some (s', m) => if Legal N m c.2 then some (s', fun i => mvp (m i) (c.2 i)) else none

def runS (N : ℕ) (t : Tab k) (c : Cfg k) : ℕ → Option (Cfg k)
  | 0 => some c
  | n + 1 => (runS N t c n).bind (stepS N t)

def fS (t : Tab k) (s : ℕ) : Option (ℕ × (Fin k → Fin 3)) := t.act s (fun _ => 1)

theorem vw_interior {N x : ℕ} (h0 : 0 < x) (h1 : x < N) : vw N x = 1 := by
  unfold vw
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem step_interior {N : ℕ} (t : Tab k) {s : ℕ} {x : Fin k → ℕ}
    (hint : ∀ i, 0 < x i ∧ x i < N) {s' : ℕ} {m : Fin k → Fin 3}
    (hf : fS t s = some (s', m)) :
    stepS N t (s, x) = some (s', fun i => mvp (m i) (x i)) := by
  have hv : (fun i => vw N (x i)) = fun _ => (1 : Fin 3) :=
    funext fun i => vw_interior (hint i).1 (hint i).2
  have key : t.act s (fun i => vw N (x i)) = some (s', m) := by
    rw [hv]; exact hf
  have hleg : Legal N m x := by
    intro i
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have := (hint i).1; omega
    · have := (hint i).2; omega
  simp [stepS, key, hleg]

/-- an infinite all-letter run from `s` -/
structure FRun (t : Tab k) (s : ℕ) where
  σ : ℕ → ℕ
  μ : ℕ → Fin k → Fin 3
  σ0 : σ 0 = s
  hf : ∀ n, fS t (σ n) = some (σ (n + 1), μ n)

namespace FRun

variable {t : Tab k} {s : ℕ}

def mvZ (F : FRun t s) (n : ℕ) (i : Fin k) : ℤ := ((F.μ n i).val : ℤ) - 1

theorem mvZ_abs (F : FRun t s) (n : ℕ) (i : Fin k) : |F.mvZ n i| ≤ 1 := by
  have := (F.μ n i).isLt
  unfold mvZ
  rw [abs_le]
  constructor <;> omega

/-- periodicity of the all-letter run once it returns to `s` -/
theorem per_σ (F : FRun t s) {p : ℕ} (hp : F.σ p = s) :
    ∀ n, F.σ (n + p) = F.σ n ∧ F.μ (n + p) = F.μ n := by
  intro n
  induction n with
  | zero =>
    have h0 : F.σ (0 + p) = F.σ 0 := by rw [zero_add, hp, F.σ0]
    refine ⟨h0, ?_⟩
    have h1 := F.hf (0 + p)
    have h2 := F.hf 0
    rw [h0] at h1
    rw [h1] at h2
    exact (Prod.mk.inj (Option.some.inj h2)).2
  | succ n ih =>
    have h1 := F.hf (n + p)
    have h2 := F.hf n
    rw [ih.1, h2] at h1
    have e := Option.some.inj h1
    have e1 : F.σ (n + 1) = F.σ (n + p + 1) := (Prod.mk.inj e).1
    have hs : F.σ (n + 1 + p) = F.σ (n + 1) := by
      rw [show n + 1 + p = n + p + 1 by ring]; exact e1.symm
    refine ⟨hs, ?_⟩
    have h3 := F.hf (n + 1 + p)
    have h4 := F.hf (n + 1)
    rw [hs] at h3
    rw [h3] at h4
    exact (Prod.mk.inj (Option.some.inj h4)).2

theorem σ_mul_add (F : FRun t s) {p : ℕ} (hp : F.σ p = s) (a r : ℕ) :
    F.σ (a * p + r) = F.σ r := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (a + 1) * p + r = (a * p + r) + p by ring, (F.per_σ hp _).1, ih]

theorem mvZ_per (F : FRun t s) {p : ℕ} (hp : F.σ p = s) (m : ℕ) :
    ∀ i, F.mvZ (m + p) i = F.mvZ m i := by
  intro i
  unfold mvZ
  rw [(F.per_σ hp m).2]

end FRun

/-- the run of the table agrees with the integer walk while interior -/
theorem run_interior (N : ℕ) (t : Tab k) {s : ℕ} (F : FRun t s) (x : Fin k → ℕ)
    (hint : ∀ i, 0 < x i ∧ x i < N) :
    ∀ n : ℕ, (∀ m < n, ∀ i, 0 < pos (fun i => (x i : ℤ)) F.mvZ m i ∧
        pos (fun i => (x i : ℤ)) F.mvZ m i < (N : ℤ)) →
      runS N t (s, x) n = some (F.σ n, fun i => (pos (fun i => (x i : ℤ)) F.mvZ n i).toNat) ∧
      ∀ i, 0 ≤ pos (fun i => (x i : ℤ)) F.mvZ n i ∧
        pos (fun i => (x i : ℤ)) F.mvZ n i ≤ (N : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, fun i => ?_⟩
    · simp [runS, F.σ0, pos]
    · have := hint i
      simp only [pos, Finset.range_zero, Finset.sum_empty, add_zero]
      constructor <;> omega
  | succ n ih =>
    intro hn
    obtain ⟨ih1, ih2⟩ := ih (fun m hm => hn m (by omega))
    have hI := hn n (by omega)
    have hint' : ∀ i, 0 < (pos (fun i => (x i : ℤ)) F.mvZ n i).toNat ∧
        (pos (fun i => (x i : ℤ)) F.mvZ n i).toNat < N := by
      intro i
      have := hI i
      constructor <;> omega
    have hst := step_interior (N := N) t hint' (F.hf n)
    refine ⟨?_, ?_⟩
    · show (runS N t (s, x) n).bind (stepS N t) = _
      rw [ih1, Option.bind_some, hst]
      congr 1
      refine Prod.ext rfl ?_
      funext i
      show mvp (F.μ n i) _ = (pos (fun i => (x i : ℤ)) F.mvZ (n + 1) i).toNat
      rw [pos_succ]
      have := hI i
      have h3 := (F.μ n i).isLt
      have : F.mvZ n i = ((F.μ n i).val : ℤ) - 1 := rfl
      unfold mvp
      omega
    · exact pos_range_succ F.mvZ_abs hI

end Agafonov.Holzer.Sim
