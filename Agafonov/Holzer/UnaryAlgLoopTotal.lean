import Agafonov.Holzer.UnaryAlgRound
import Agafonov.Holzer.UnaryDiagCodeEx
import Agafonov.Holzer.UnaryDiagTotal

/-!
# Totalization for nonfinal-state blocking

The diagonal predicate in Holzer's Theorem 17 uses nonfinal-state blocking.
Flipping the final bits before and after table totalization preserves this
predicate. A blocking witness with either final bit bounds the simulation time
of every reachable continuing round.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Sim Agafonov.Holzer.Diag

def flipFin {k : ℕ} (t : Tab k) : Tab k :=
  { t with fin := fun s => !(t.fin s) }

theorem flipFin_ok {k : ℕ} {t : Tab k} (ht : TabOk t) :
    TabOk (flipFin t) := ht

private theorem stepS_flipFin {k : ℕ} (N : ℕ) (t : Tab k) :
    stepS N (flipFin t) = stepS N t := rfl

private theorem runS_flipFin {k : ℕ} (N : ℕ) (t : Tab k) (c : Cfg k) (j : ℕ) :
    runS N (flipFin t) c j = runS N t c j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (runS N (flipFin t) c j).bind (stepS N (flipFin t)) =
      (runS N t c j).bind (stepS N t)
    rw [ih, stepS_flipFin]

private theorem flipFin_flipFin {k : ℕ} (t : Tab k) : flipFin (flipFin t) = t := by
  cases t
  simp only [flipFin, Bool.not_not]

theorem flipFin_acc_iff {k : ℕ} (N : ℕ) (t : Tab k) :
    AccTab N (flipFin t) ↔ BlocksNon N t := by
  constructor
  · rintro ⟨j, c, hr, hs, hf⟩
    rw [runS_flipFin] at hr
    rw [stepS_flipFin] at hs
    have hfin : (!(t.fin c.1)) = true := hf
    refine ⟨j, c, hr, hs, ?_⟩
    cases hval : t.fin c.1 with
    | false => rfl
    | true =>
      rw [hval] at hfin
      change false = true at hfin
      cases hfin
  · rintro ⟨j, c, hr, hs, hf⟩
    refine ⟨j, c, ?_, ?_, ?_⟩
    · rw [runS_flipFin]
      exact hr
    · rw [stepS_flipFin]
      exact hs
    · change (!(t.fin c.1)) = true
      rw [hf]
      rfl

theorem flipFin_blocks_iff {k : ℕ} (N : ℕ) (t : Tab k) :
    BlocksNon N (flipFin t) ↔ AccTab N t := by
  rw [← flipFin_acc_iff, flipFin_flipFin]

/-- A decoded table with positive state count has a valid start state and
transitions closed on the decoded state range (Holzer, 2002, Theorem 17). -/
theorem codeTab_ok_of_pos (k e : ℕ) (hq : 0 < codeQ e) : TabOk (codeTab k e) := by
  refine ⟨hq, ?_, ?_⟩
  · intro s v s' mv h
    change codeAct k e s v = some (s', mv) at h
    unfold codeAct at h
    split at h
    · have hd := congrArg Prod.fst (Option.some.inj h)
      change _ % codeQ e = s' at hd
      change s' < codeQ e
      rw [← hd]
      exact Nat.mod_lt _ hq
    · cases h
  · intro s hs v
    change codeQ e ≤ s at hs
    change codeAct k e s v = none
    unfold codeAct
    rw [if_neg (fun h => (not_lt_of_ge hs) h.1)]

/-- Table admissibility provides the validity premise of the simulation in
Holzer's Theorem 17. -/
theorem valid_of_tabOk {k : ℕ} {t : Tab k} (ht : TabOk t) : t.Valid :=
  ⟨ht.1, fun s _ v s' mv h => ht.2.1 s v s' mv h⟩

/-- Totalization with nonfinal-state blocking as the acceptance convention
in Holzer's Theorem 17. -/
noncomputable def totalBlocksTab {k : ℕ} (t : Tab k) : Tab k :=
  flipFin (totalTab (flipFin t))

/-- Flipping final bits leaves the control size of the totalization unchanged
(Holzer, 2002, Theorem 17). -/
theorem totalBlocksTab_count {k : ℕ} (t : Tab k) :
    (totalBlocksTab t).q = (totalTab t).q := rfl

/-- Totalization produces a blocking run and preserves the diagonal predicate
on every tape with at least one position (Holzer, 2002, Theorem 17). -/
theorem totalBlocksTab_spec {k : ℕ} {t : Tab k} (ht : TabOk t) :
    TabOk (totalBlocksTab t) ∧ ∀ N, 1 ≤ N →
      (AccTab N (totalBlocksTab t) ∨ BlocksNon N (totalBlocksTab t)) ∧
        (BlocksNon N (totalBlocksTab t) ↔ BlocksNon N t) := by
  obtain ⟨hT, hAcc, hDich⟩ := totalTab_spec (flipFin_ok ht)
  refine ⟨flipFin_ok hT, ?_⟩
  intro N hN
  have hBlock : BlocksNon N (totalBlocksTab t) ↔ AccTab N (totalTab (flipFin t)) :=
    flipFin_blocks_iff N _
  have hAccept : AccTab N (totalBlocksTab t) ↔ BlocksNon N (totalTab (flipFin t)) :=
    flipFin_acc_iff N _
  refine ⟨?_, hBlock.trans ((hAcc N hN).trans (flipFin_acc_iff N t))⟩
  rcases hDich N hN with h | h
  · exact Or.inr (hBlock.mpr h)
  · exact Or.inl (hAccept.mpr h)

/-- A table has an odd code of the same head count whose run always blocks
and preserves nonfinal-state blocking (Holzer, 2002, Theorem 17). -/
theorem exists_total_code_preserving_blocks {k : ℕ} {t : Tab k} (ht : TabOk t) :
    ∃ E, E < 2 ^ codeBits k (totalTab t).q ∧ Odd E ∧
      codeQ E = (totalTab t).q ∧ TabOk (codeTab k E) ∧ ∀ N, 1 ≤ N →
      (AccTab N (codeTab k E) ∨ BlocksNon N (codeTab k E)) ∧
        (BlocksNon N (codeTab k E) ↔ BlocksNon N t) := by
  obtain ⟨hS, hSpec⟩ := totalBlocksTab_spec ht
  obtain ⟨E, hBound, hOdd, hq, hAct, hFin⟩ := exists_code_lt k (totalBlocksTab t) hS
  have hPos : 0 < codeQ E := by
    rw [hq]
    exact hS.1
  refine ⟨E, hBound, hOdd, hq, codeTab_ok_of_pos k E hPos, ?_⟩
  intro N hN
  obtain ⟨hDich, hPreserve⟩ := hSpec N hN
  have hBlock : BlocksNon N (totalBlocksTab t) ↔ BlocksNon N (codeTab k E) :=
    blocksNon_congr N hS hq.symm (fun a v => (hAct a v).symm) hFin
  have hAccept : AccTab N (totalBlocksTab t) ↔ AccTab N (codeTab k E) :=
    accTab_congr N hS hq.symm (fun a v => (hAct a v).symm) hFin
  exact ⟨hDich.imp hAccept.mp hBlock.mp, hBlock.symm.trans hPreserve⟩

/-- A positive-state diagonal code admits an odd total code preserving its
diagonal predicate on every input length (Holzer, 2002, Theorem 17). -/
theorem exists_total_code_of_pos (k e : ℕ) (hq : 0 < codeQ e) :
    ∃ E, E < 2 ^ codeBits k (totalTab (codeTab k e)).q ∧ Odd E ∧
      codeQ E = (totalTab (codeTab k e)).q ∧ TabOk (codeTab k E) ∧ ∀ N, 1 ≤ N →
      (AccTab N (codeTab k E) ∨ BlocksNon N (codeTab k E)) ∧
        (BlocksNon N (codeTab k E) ↔ BlocksNon N (codeTab k e)) :=
  exists_total_code_preserving_blocks (codeTab_ok_of_pos k e hq)

/-- For a table run that blocks, a raw round either returns the blocked
state's finality outcome or advances time strictly toward the blocking time
(Holzer, 2002, Theorem 17). -/
theorem rd_descent_of_halt {n N : ℕ} {t : Tab (n + 1)} (hv : t.Valid)
    (hN : 10 * (t.q + 1) ≤ N) {τ : ℕ} {cb : Cfg (n + 1)}
    (hb : runS N t (0, fun _ => 1) τ = some cb) (hstop : stepS N t cb = none)
    {st : St n} {j : ℕ} (hI : Inv N t st) (hr : Reach N t st j)
    {r : Res n} (h : RdR N t st r) :
    r = (if t.fin cb.1 then Res.rej else Res.acc) ∨
      ∃ st' j', r = Res.cont st' ∧ Inv N t st' ∧ Reach N t st' j' ∧ j < j' ∧ j' ≤ τ := by
  have extend_run (c : Cfg (n + 1)) (d : ℕ) (hd : runS N t (st.cfg N) d = some c) :
      runS N t (0, fun _ => 1) (j + d) = some c := by
    rw [runS_add]
    unfold Reach at hr
    rw [hr]
    exact hd
  have terminal_bit {st₁ : St n} (hp : Pre N t st st₁) (hs : st₁.step N t = none) :
      t.fin st₁.s = t.fin cb.1 := by
    obtain ⟨_, _, d, hd⟩ := pre_spec hv hN hI hp
    have hrun := extend_run (st₁.cfg N) d hd
    have htime : j + d = τ :=
      le_antisymm (reach_le hb hstop hrun) (reach_le hrun (step_none hs) hb)
    rw [htime, hb] at hrun
    exact congrArg (fun c : Cfg (n + 1) => t.fin c.1) (Option.some.inj hrun).symm
  cases h with
  | step st₁ st₂ hp hs =>
    obtain ⟨hI₁, hm, d, hd⟩ := pre_spec hv hN hI hp
    have hN₁ : st₁.e + 1 ≤ N := by
      have he := hI₁.he
      omega
    have hnext : Reach N t st₂ (j + d + 1) := by
      change (runS N t (0, fun _ => 1) (j + d)).bind (stepS N t) = _
      rw [extend_run (st₁.cfg N) d hd]
      exact step_some hN₁ hs
    exact Or.inr ⟨st₂, j + d + 1, rfl, hI₁.step hv hN hm hs, hnext,
      by omega, reach_le hb hstop hnext⟩
  | accept st₁ hp hs hf =>
    have hfin : t.fin cb.1 = false := (terminal_bit hp hs).symm.trans hf
    exact Or.inl (by simp [hfin])
  | final st₁ hp hs hf =>
    have hfin : t.fin cb.1 = true := (terminal_bit hp hs).symm.trans hf
    exact Or.inl (by simp [hfin])
  | stuck hm hc =>
    exfalso
    obtain ⟨c, hd⟩ := chk_none hv hN hI hm hc (τ + 1 - j)
    have hreach := extend_run c (τ + 1 - j) hd
    have hj := reach_le hb hstop hr
    have hbound := reach_le hb hstop hreach
    omega

#print axioms flipFin_ok
#print axioms flipFin_acc_iff
#print axioms flipFin_blocks_iff
#print axioms codeTab_ok_of_pos
#print axioms valid_of_tabOk
#print axioms totalBlocksTab_count
#print axioms totalBlocksTab_spec
#print axioms exists_total_code_preserving_blocks
#print axioms exists_total_code_of_pos
#print axioms rd_descent_of_halt

end Agafonov.Holzer.Alg
