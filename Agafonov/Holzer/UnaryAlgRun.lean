module
public import Agafonov.Holzer.UnarySimCycle
@[expose] public section

/-!
# Run lemmas for the table machine (Theorem 17, upper bound)

Concatenation of runs, prefixes, displacement bounds and the link between an all-interior run
and the state orbit `orb`.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Sim

variable {k : ℕ}

/-- Runs concatenate. -/
theorem runS_add (N : ℕ) (t : Tab k) (c : Cfg k) (a b : ℕ) :
    runS N t c (a + b) = (runS N t c a).bind (fun c' => runS N t c' b) := by
  induction b with
  | zero => cases h : runS N t c a <;> simp [runS]
  | succ b ih =>
    show (runS N t c (a + b)).bind (stepS N t) = _
    rw [ih]
    cases h : runS N t c a <;> simp [runS]

theorem runS_succ_some {N : ℕ} {t : Tab k} {c c' : Cfg k} {d : ℕ}
    (h : runS N t c (d + 1) = some c') :
    ∃ cd, runS N t c d = some cd ∧ stepS N t cd = some c' := by
  have h' : (runS N t c d).bind (stepS N t) = some c' := h
  cases hd : runS N t c d with
  | none => rw [hd] at h'; simp at h'
  | some cd => rw [hd] at h'; exact ⟨cd, rfl, h'⟩

/-- Every prefix of a defined run is defined. -/
theorem runS_prefix {N : ℕ} {t : Tab k} {c c' : Cfg k} {d : ℕ}
    (h : runS N t c d = some c') : ∀ m ≤ d, ∃ cm, runS N t c m = some cm := by
  induction d generalizing c' with
  | zero =>
    intro m hm
    have : m = 0 := by omega
    subst this
    exact ⟨c, rfl⟩
  | succ d ih =>
    intro m hm
    obtain ⟨cd, hd, _⟩ := runS_succ_some h
    by_cases hmd : m ≤ d
    · exact ih hd m hmd
    · have : m = d + 1 := by omega
      subst this
      exact ⟨c', h⟩

theorem step_dist {N : ℕ} {t : Tab k} {c c' : Cfg k} (h : stepS N t c = some c') (i : Fin k) :
    c.2 i ≤ c'.2 i + 1 ∧ c'.2 i ≤ c.2 i + 1 := by
  unfold stepS at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · cases h
      have := Fin.isLt (‹Fin k → Fin 3› i)
      simp only [mvp]
      omega
    · exact absurd h (by simp)

/-- A run of length `d` moves each head by at most `d`. -/
theorem run_dist {N : ℕ} {t : Tab k} {c c' : Cfg k} {d : ℕ}
    (h : runS N t c d = some c') (i : Fin k) :
    c.2 i ≤ c'.2 i + d ∧ c'.2 i ≤ c.2 i + d := by
  induction d generalizing c' with
  | zero =>
    have : c' = c := by simpa [runS] using h.symm
    subst this
    omega
  | succ d ih =>
    obtain ⟨cd, hd, hs⟩ := runS_succ_some h
    have h1 := ih hd
    have h2 := step_dist hs i
    omega

theorem step_interior_fS {N : ℕ} {t : Tab k} {c c' : Cfg k}
    (hint : ∀ i, 0 < c.2 i ∧ c.2 i < N) (h : stepS N t c = some c') :
    ∃ m, fS t c.1 = some (c'.1, m) := by
  have hv : (fun i => vw N (c.2 i)) = fun _ => (1 : Fin 3) :=
    funext fun i => vw_interior (hint i).1 (hint i).2
  unfold stepS at h
  rw [hv] at h
  have hf : fS t c.1 = t.act c.1 (fun _ => 1) := rfl
  rw [← hf] at h
  cases hh : fS t c.1 with
  | none => rw [hh] at h; simp at h
  | some r =>
    obtain ⟨s', m⟩ := r
    rw [hh] at h
    simp only at h
    split at h
    · cases h
      exact ⟨m, rfl⟩
    · exact absurd h (by simp)

/-- An all-interior run follows the state orbit. -/
theorem orb_of_run {N : ℕ} {t : Tab k} {c c' : Cfg k} {d : ℕ}
    (h : runS N t c d = some c')
    (hint : ∀ m < d, ∀ cm, runS N t c m = some cm → ∀ i, 0 < cm.2 i ∧ cm.2 i < N) :
    c'.1 = orb t c.1 d ∧ ∀ m < d, (fS t (orb t c.1 m)).isSome := by
  induction d generalizing c' with
  | zero =>
    have : c' = c := by simpa [runS] using h.symm
    subst this
    exact ⟨rfl, fun m hm => absurd hm (by omega)⟩
  | succ d ih =>
    obtain ⟨cd, hd, hs⟩ := runS_succ_some h
    obtain ⟨ih1, ih2⟩ := ih hd (fun m hm cm hcm => hint m (by omega) cm hcm)
    obtain ⟨mv, hf⟩ := step_interior_fS (hint d (by omega) cd hd) hs
    rw [ih1] at hf
    have hstp : stp t (orb t c.1 d) = (c'.1, mv) := by simp [stp, hf]
    refine ⟨?_, ?_⟩
    · show c'.1 = (stp t (orb t c.1 d)).1
      rw [hstp]
    · intro m hm
      by_cases hmd : m < d
      · exact ih2 m hmd
      · have : m = d := by omega
        subst this
        simp [hf]

/-- The all-letter run along `F` follows the orbit. -/
theorem frun_orb {t : Tab k} {s : ℕ} (F : FRun t s) :
    ∀ n, F.σ n = orb t s n ∧ F.μ n = (stp t (orb t s n)).2 := by
  intro n
  induction n with
  | zero =>
    refine ⟨by simpa [orb] using F.σ0, ?_⟩
    have h := F.hf 0
    rw [F.σ0] at h
    have e0 : orb t s 0 = s := rfl
    rw [e0]
    simp [stp, h]
  | succ n ih =>
    have hs : F.σ (n + 1) = orb t s (n + 1) := by
      have h := F.hf n
      rw [ih.1] at h
      show _ = (stp t (orb t s n)).1
      simp [stp, h]
    refine ⟨hs, ?_⟩
    have h := F.hf (n + 1)
    rw [hs] at h
    simp [stp, h]

end Agafonov.Holzer.Alg
