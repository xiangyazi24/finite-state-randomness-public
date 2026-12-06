module
public import Agafonov.Holzer.UnaryDiagDfsSim
@[expose] public section

/-!
# Totalization of a table (Holzer 2002, Theorem 17)

Every table `t` is replaced by a table `totalTab t` with the same acceptance on every
tape length `N ≥ 1` which, on every such tape, halts either in a final or in a non-final
state: it runs the stackless reverse depth-first search of the configuration graph of the
drained table `tbar t`, looking for the start configuration below the root.
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim PortDFS

variable {k : ℕ}

/-- The root state of the drained table. -/
def rootS (t : Tab k) : Fin (tbar t).q := ⟨t.q, Nat.lt_succ_self _⟩

theorem posV_root (t : Tab k) (N : ℕ) : posV (rootV t N) = fun _ => 0 := by
  funext j
  simp [posV, rootV]

theorem phrel_root (t : Tab k) (N : ℕ) :
    PhRel (tbar t) N (.enter (rootV t N)) (.enter (rootS t), fun _ => 0) :=
  Prod.ext rfl (posV_root t N).symm

theorem goal_iff {t : Tab k} {N : ℕ} (hN : 1 ≤ N) (x : Vtx k (tbar t) N) :
    goalV (tbar t) N x ↔ x = startV t hN := by
  constructor
  · rintro ⟨h0, h1⟩
    exact Prod.ext (Fin.ext h0) (funext fun j => Fin.ext (h1 j))
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

theorem dfs_run_phase {t : Tab k} (ht : TabOk t) {N : ℕ} (hN : 1 ≤ N) {n : ℕ}
    {p : Phase (Vtx k (tbar t) N) ((tbar t).q * 3 ^ k)}
    (hp : Phase.run (cfgGraph (tbar t) N) (goalV (tbar t) N) n (.enter (rootV t N)) = p) :
    ∃ c', ReachC N (dfsCtl (tbar t) (rootS t)) (.init, fun _ => 1) c' ∧
      PhRel (tbar t) N p c' := by
  subst hp
  obtain ⟨c', r1, h1⟩ := sim_run (rootS t) (tbar_ok ht) hN n _ _ (phrel_root t N)
  exact ⟨c', reachC_trans (init_reach (N := N) (rootS t)) r1, h1⟩

theorem dfs_dichotomy {t : Tab k} (ht : TabOk t) {N : ℕ} (hN : 1 ≤ N) :
    (startV t hN ∈ (cfgGraph (tbar t) N).Basin (rootV t N) ∧
      ∃ n p, runC N (dfsCtl (tbar t) (rootS t)) (.init, fun _ => 1) n = some p ∧
        stepC N (dfsCtl (tbar t) (rootS t)) p = none ∧
        (dfsCtl (tbar t) (rootS t)).fin p.1 = true) ∨
    (startV t hN ∉ (cfgGraph (tbar t) N).Basin (rootV t N) ∧
      ∃ n p, runC N (dfsCtl (tbar t) (rootS t)) (.init, fun _ => 1) n = some p ∧
        stepC N (dfsCtl (tbar t) (rootS t)) p = none ∧
        (dfsCtl (tbar t) (rootS t)).fin p.1 = false) := by
  have hr := root_blocked ht N
  rcases Phase.dfs_total (cfgGraph (tbar t) N) (goalV (tbar t) N) (rootV t N) hr with hf | he
  · left
    obtain ⟨c', r1, h1⟩ := dfs_run_phase ht hN hf
    obtain ⟨c1, c2⟩ := c'
    have h1' : c1 = .yes := h1
    subst h1'
    obtain ⟨n, hn⟩ := r1
    refine ⟨?_, n, (.yes, c2), hn, stepC_none rfl, rfl⟩
    obtain ⟨x, hx, hg⟩ := (Phase.dfs_found_iff (cfgGraph (tbar t) N) (goalV (tbar t) N)
      (rootV t N) hr).1 hf
    rw [(goal_iff hN x).1 hg] at hx
    exact hx
  · right
    obtain ⟨c', r1, h1⟩ := dfs_run_phase ht hN he
    obtain ⟨c1, c2⟩ := c'
    have h1' : c1 = .no := h1
    subst h1'
    obtain ⟨n, hn⟩ := r1
    refine ⟨?_, n, (.no, c2), hn, stepC_none rfl, rfl⟩
    intro hb
    exact (Phase.dfs_exhausted_iff (cfgGraph (tbar t) N) (goalV (tbar t) N)
      (rootV t N) hr).1 he _ hb ((goal_iff hN _).2 rfl)

/-- The totalized table. -/
noncomputable def totalTab (t : Tab k) : Tab k :=
  mkTab (dfsCtl (tbar t) (rootS t)) DState.init

theorem totalTab_spec {t : Tab k} (ht : TabOk t) :
    TabOk (totalTab t) ∧ (∀ N, 1 ≤ N → (AccTab N (totalTab t) ↔ AccTab N t)) ∧
      (∀ N, 1 ≤ N → AccTab N (totalTab t) ∨ BlocksNon N (totalTab t)) := by
  refine ⟨mkTab_ok _ _, fun N hN => ?_, fun N hN => ?_⟩
  · rw [accept_iff_basin ht hN]
    rcases dfs_dichotomy ht hN with ⟨hb, hrun⟩ | ⟨hb, hrun⟩
    · exact ⟨fun _ => hb, fun _ =>
        (mkTab_acc (dfsCtl (tbar t) (rootS t)) DState.init N true).1 hrun⟩
    · have hbl : BlocksNon N (totalTab t) :=
        (mkTab_acc (dfsCtl (tbar t) (rootS t)) DState.init N false).1 hrun
      exact ⟨fun ha => (accTab_not_blocks N (totalTab t) ⟨ha, hbl⟩).elim, fun hs => (hb hs).elim⟩
  · rcases dfs_dichotomy ht hN with ⟨_, hrun⟩ | ⟨_, hrun⟩
    · exact Or.inl ((mkTab_acc (dfsCtl (tbar t) (rootS t)) DState.init N true).1 hrun)
    · exact Or.inr ((mkTab_acc (dfsCtl (tbar t) (rootS t)) DState.init N false).1 hrun)

end Agafonov.Holzer.Diag
