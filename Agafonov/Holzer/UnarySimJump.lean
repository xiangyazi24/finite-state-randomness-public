module
public import Agafonov.Holzer.UnarySimTab
@[expose] public section

/-!
# The jump lemma for table machines
-/

namespace Agafonov.Holzer.Sim

open Agafonov.Holzer.Hit

variable {k : ℕ}

theorem jump_spec (N : ℕ) (t : Tab k) {s : ℕ} (F : FRun t s) {p : ℕ} (hp : 0 < p)
    (hps : F.σ p = s) (x : Fin k → ℕ) (hint : ∀ i, 0 < x i ∧ x i < N)
    {t' r : ℕ} {i : Fin k} {b : ℤ}
    (hc : Cand (N : ℤ) (fun i => (x i : ℤ)) F.mvZ p t' r i b)
    (hmin : ∀ t'' r' i' b', Cand (N : ℤ) (fun i => (x i : ℤ)) F.mvZ p t'' r' i' b' →
      t' < t'' ∨ (t' = t'' ∧ r ≤ r')) :
    runS N t (s, x) (t' * p + r) =
      some (F.σ r, fun j => ((x j : ℤ) + t' * Dsum F.mvZ p j + Opre F.mvZ r j).toNat) ∧
    (∀ j, 0 ≤ (x j : ℤ) + t' * Dsum F.mvZ p j + Opre F.mvZ r j ∧
      (x j : ℤ) + t' * Dsum F.mvZ p j + Opre F.mvZ r j ≤ N) ∧
    (∃ j, (x j : ℤ) + t' * Dsum F.mvZ p j + Opre F.mvZ r j = 0 ∨
      (x j : ℤ) + t' * Dsum F.mvZ p j + Opre F.mvZ r j = N) ∧
    ∀ m < t' * p + r, ∃ c, runS N t (s, x) m = some c := by
  have per : ∀ m, F.mvZ (m + p) = F.mvZ m := fun m => funext (F.mvZ_per hps m)
  have hint' : Interior (N : ℤ) (fun i => (x i : ℤ)) := fun i => by
    have := hint i
    show 0 < (x i : ℤ) ∧ (x i : ℤ) < N
    constructor <;> omega
  obtain ⟨hhit, hbefore⟩ := min_cand hp per F.mvZ_abs hint' hc hmin
  obtain ⟨hrun, hrange⟩ := run_interior N t F x hint (t' * p + r) hbefore
  rw [F.σ_mul_add hps] at hrun
  have hpos : ∀ j, pos (fun i => (x i : ℤ)) F.mvZ (t' * p + r) j =
      (x j : ℤ) + t' * Dsum F.mvZ p j + Opre F.mvZ r j := fun j => pos_periodic per t' r j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrun]
    simp only [hpos]
  · intro j; rw [← hpos]; exact hrange j
  · obtain ⟨j, hj⟩ := hhit
    exact ⟨j, by rw [← hpos]; exact hj⟩
  · intro m hm
    exact ⟨_, (run_interior N t F x hint m (fun m' hm' => hbefore m' (by omega))).1⟩

theorem no_cand_run (N : ℕ) (t : Tab k) {s : ℕ} (F : FRun t s) {p : ℕ} (hp : 0 < p)
    (hps : F.σ p = s) (x : Fin k → ℕ) (hint : ∀ i, 0 < x i ∧ x i < N)
    (hno : ∀ t' r i b, ¬ Cand (N : ℤ) (fun i => (x i : ℤ)) F.mvZ p t' r i b) :
    ∀ n, ∃ c, runS N t (s, x) n = some c := by
  have per : ∀ m, F.mvZ (m + p) = F.mvZ m := fun m => funext (F.mvZ_per hps m)
  have hint' : Interior (N : ℤ) (fun i => (x i : ℤ)) := fun i => by
    have := hint i
    show 0 < (x i : ℤ) ∧ (x i : ℤ) < N
    constructor <;> omega
  have hall := no_cand_interior hp per F.mvZ_abs hint' hno
  intro n
  exact ⟨_, (run_interior N t F x hint n (fun m _ => hall m)).1⟩

end Agafonov.Holzer.Sim
