module
public import Agafonov.Holzer.UnaryAlgJumpSt
public import Agafonov.Holzer.UnaryDiag
public import Mathlib.Data.Finset.Max
@[expose] public section

/-!
# One round of the upper-bound algorithm (Theorem 17)

A round is an optional checkpoint (every `q + 1` steps) followed by one ordinary step.  The
relation `RoundOutcome` lists the admissible outcomes (the choice of the near slot and of the winning
head is left free); the register program of the upper bound realises one of them.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer.Sim Agafonov.Holzer.Diag

variable {n : ℕ}

/-- The outcome of a round. -/
inductive Res (n : ℕ)
  | acc : Res n
  | rej : Res n
  | cont (st : St n) : Res n

/-- The admissible outcomes of a checkpoint (`none`: the run never stops). -/
inductive CheckpointOutcome (N : ℕ) (t : Tab (n + 1)) (st : St n) : Option (St n) → Prop
  | small (h : st.e ≤ 2 * t.q + 2) : CheckpointOutcome N t st (some (st.setM 0))
  | anchor (h : 2 * t.q + 2 < st.e) (j : Fin n) (hj : near N t.q (st.xs j)) :
      CheckpointOutcome N t st (some (st.reanchor N j))
  | jump (h : 2 * t.q + 2 < st.e) (hn : ∀ j, ¬ near N t.q (st.xs j)) (hw : Fin (n + 1))
      (hW : IsWin N t st hw) : CheckpointOutcome N t st (some (st.jump N t hw))
  | stuck (h : 2 * t.q + 2 < st.e) (hn : ∀ j, ¬ near N t.q (st.xs j))
      (hz : ∀ h, hdr t st.s h = 0) : CheckpointOutcome N t st none

/-- The state before the ordinary step of a round. -/
def Pre (N : ℕ) (t : Tab (n + 1)) (st st1 : St n) : Prop :=
  (st.m = t.q + 1 ∧ CheckpointOutcome N t st (some st1)) ∨ (st.m ≠ t.q + 1 ∧ st1 = st)

/-- The admissible outcomes of a round. -/
inductive RoundOutcome (N : ℕ) (t : Tab (n + 1)) (st : St n) : Res n → Prop
  | step (st1 st2 : St n) (h1 : Pre N t st st1) (h2 : st1.step N t = some st2) :
      RoundOutcome N t st (Res.cont st2)
  | accept (st1 : St n) (h1 : Pre N t st st1) (h2 : st1.step N t = none)
      (hf : t.fin st1.s = false) : RoundOutcome N t st Res.acc
  | final (st1 : St n) (h1 : Pre N t st st1) (h2 : st1.step N t = none)
      (hf : t.fin st1.s = true) : RoundOutcome N t st Res.rej
  | stuck (hm : st.m = t.q + 1) (hc : CheckpointOutcome N t st none) : RoundOutcome N t st Res.rej

/-- The state `st` represents the configuration reached after `j` steps from the start. -/
def Reach (N : ℕ) (t : Tab (n + 1)) (st : St n) (j : ℕ) : Prop :=
  runS N t (0, fun _ => 1) j = some (st.cfg N)

theorem chk_some {N : ℕ} {t : Tab (n + 1)} (hv : t.Valid) (hN : 10 * (t.q + 1) ≤ N)
    {st st1 : St n} (hI : Inv N t st) (hm : st.m = t.q + 1) (h : CheckpointOutcome N t st (some st1)) :
    Inv N t st1 ∧ ∃ d, runS N t (st.cfg N) d = some (st1.cfg N) := by
  cases h with
  | small h => exact ⟨hI.setM h, 0, rfl⟩
  | anchor h j hj =>
    refine ⟨hI.reanchor hN j hj, 0, ?_⟩
    show some (st.cfg N) = some ((st.reanchor N j).cfg N)
    rw [reanchor_cfg j (hI.hx j)]
  | jump h hn hw hW => exact jump_spec hv hN hI hm h hn hW

theorem chk_none {N : ℕ} {t : Tab (n + 1)} (hv : t.Valid) (hN : 10 * (t.q + 1) ≤ N)
    {st : St n} (hI : Inv N t st) (hm : st.m = t.q + 1) (h : CheckpointOutcome N t st none) :
    ∀ d, ∃ c, runS N t (st.cfg N) d = some c := by
  cases h with
  | stuck h hn hz =>
    have hfar := far_of_not_near hI hN h hn
    have hl := lookback_of_inv hv hI hm hfar
    exact nodrift_run hv hl (fun h => st.lp N (st.f h)) (fun h => hfar (st.f h)) hz

theorem pre_spec {N : ℕ} {t : Tab (n + 1)} (hv : t.Valid) (hN : 10 * (t.q + 1) ≤ N)
    {st st1 : St n} (hI : Inv N t st) (h : Pre N t st st1) :
    Inv N t st1 ∧ st1.m ≤ t.q ∧ ∃ d, runS N t (st.cfg N) d = some (st1.cfg N) := by
  rcases h with ⟨hm, hc⟩ | ⟨hm, rfl⟩
  · obtain ⟨hI1, d, hd⟩ := chk_some hv hN hI hm hc
    refine ⟨hI1, ?_, d, hd⟩
    cases hc with
    | small h => show 0 ≤ t.q; omega
    | anchor h j hj => show 0 ≤ t.q; omega
    | jump h hn hw hW => show 0 ≤ t.q; omega
  · exact ⟨hI, by have := hI.hm; omega, 0, rfl⟩

theorem reach_le {N : ℕ} {t : Tab (n + 1)} {τ j : ℕ} {cb c : Cfg (n + 1)}
    (hb : runS N t (0, fun _ => 1) τ = some cb) (hstop : stepS N t cb = none)
    (hj : runS N t (0, fun _ => 1) j = some c) : j ≤ τ := by
  by_contra hlt
  obtain ⟨c', hc'⟩ := runS_prefix hj (τ + 1) (by omega)
  have : runS N t (0, fun _ => 1) (τ + 1) = none := by
    show (runS N t (0, fun _ => 1) τ).bind (stepS N t) = none
    rw [hb]
    exact hstop
  rw [this] at hc'
  exact absurd hc' (by simp)

theorem rd_sound {N : ℕ} {t : Tab (n + 1)} (hv : t.Valid) (hN : 10 * (t.q + 1) ≤ N)
    {st : St n} {j : ℕ} (hI : Inv N t st) (hr : Reach N t st j) (h : RoundOutcome N t st Res.acc) :
    BlocksNon N t := by
  cases h with
  | accept st1 h1 h2 hf =>
    obtain ⟨_, _, d, hd⟩ := pre_spec hv hN hI h1
    refine ⟨j + d, st1.cfg N, ?_, step_none h2, hf⟩
    rw [runS_add]
    unfold Reach at hr
    rw [hr]
    exact hd

theorem rd_complete {N : ℕ} {t : Tab (n + 1)} (hv : t.Valid) (hN : 10 * (t.q + 1) ≤ N)
    (hB : BlocksNon N t) {st : St n} {j : ℕ} (hI : Inv N t st) (hr : Reach N t st j)
    {r : Res n} (h : RoundOutcome N t st r) :
    r = Res.acc ∨ ∃ st' j', r = Res.cont st' ∧ Inv N t st' ∧ Reach N t st' j' ∧ j < j' := by
  obtain ⟨τ, cb, hb, hstop, hfin⟩ := hB
  have hrun : ∀ st1 : St n, (∃ d', runS N t (st.cfg N) d' = some (st1.cfg N)) →
      ∃ d', runS N t (0, fun _ => 1) (j + d') = some (st1.cfg N) := by
    rintro st1 ⟨d', hd'⟩
    refine ⟨d', ?_⟩
    rw [runS_add]
    unfold Reach at hr
    rw [hr]
    exact hd'
  cases h with
  | step st1 st2 h1 h2 =>
    obtain ⟨hI1, hm1, hd⟩ := pre_spec hv hN hI h1
    obtain ⟨d, hd'⟩ := hrun st1 hd
    right
    refine ⟨st2, j + d + 1, rfl, hI1.step hv hN hm1 h2, ?_, by omega⟩
    have hN' : st1.e + 1 ≤ N := by have := hI1.he; have := hI1.hm; omega
    show (runS N t (0, fun _ => 1) (j + d)).bind (stepS N t) = _
    rw [hd']
    exact step_some hN' h2
  | accept st1 h1 h2 hf => left; rfl
  | final st1 h1 h2 hf =>
    exfalso
    obtain ⟨hI1, hm1, hd⟩ := pre_spec hv hN hI h1
    obtain ⟨d, hd'⟩ := hrun st1 hd
    have h1 := reach_le hb hstop hd'
    have h3 := reach_le (j := τ) (c := cb) hd' (step_none h2) hb
    have : j + d = τ := by omega
    rw [this, hb] at hd'
    have hc : cb = st1.cfg N := Option.some.inj hd'
    have : t.fin cb.1 = true := by rw [hc]; exact hf
    rw [hfin] at this
    exact absurd this (by simp)
  | stuck hm hc =>
    exfalso
    obtain ⟨c, hc'⟩ := chk_none hv hN hI hm hc (τ + 1 - j)
    have hj : j ≤ τ := reach_le hb hstop hr
    have : runS N t (0, fun _ => 1) (j + (τ + 1 - j)) = some c := by
      rw [runS_add]
      unfold Reach at hr
      rw [hr]
      exact hc'
    have h4 := reach_le hb hstop this
    omega

/-- Some winner exists as soon as a head drifts. -/
theorem exists_win {N : ℕ} {t : Tab (n + 1)} {st : St n} (h : ∃ h, hdr t st.s h ≠ 0) :
    ∃ hw, IsWin N t st hw := by
  classical
  obtain ⟨h0, hh0⟩ := h
  have hne : (Finset.univ.filter (fun h => hdr t st.s h ≠ 0)).Nonempty :=
    ⟨h0, by simp [hh0]⟩
  obtain ⟨hw, hwS, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun h => hdr t st.s h ≠ 0))
    (fun h => (hV N t.q (hdr t st.s h) (st.hp N h) : ℚ) / ((hdr t st.s h).natAbs : ℚ)) hne
  have hdw : hdr t st.s hw ≠ 0 := by simpa using hwS
  refine ⟨hw, hdw, fun h hd => ?_⟩
  have h1 := hmin h (by simpa using hd)
  have hp1 : (0 : ℚ) < ((hdr t st.s hw).natAbs : ℚ) := by
    exact_mod_cast Int.natAbs_pos.mpr hdw
  have hp2 : (0 : ℚ) < ((hdr t st.s h).natAbs : ℚ) := by
    exact_mod_cast Int.natAbs_pos.mpr hd
  rw [div_le_div_iff₀ hp1 hp2] at h1
  exact_mod_cast h1

theorem chk_exists {N : ℕ} {t : Tab (n + 1)} {st : St n} :
    ∃ o, CheckpointOutcome N t st o := by
  by_cases he : st.e ≤ 2 * t.q + 2
  · exact ⟨_, CheckpointOutcome.small he⟩
  · have he' : 2 * t.q + 2 < st.e := by omega
    by_cases hn : ∃ j, near N t.q (st.xs j)
    · obtain ⟨j, hj⟩ := hn
      exact ⟨_, CheckpointOutcome.anchor he' j hj⟩
    · have hn' : ∀ j, ¬ near N t.q (st.xs j) := fun j hj => hn ⟨j, hj⟩
      by_cases hz : ∀ h, hdr t st.s h = 0
      · exact ⟨_, CheckpointOutcome.stuck he' hn' hz⟩
      · have hz' : ∃ h, hdr t st.s h ≠ 0 := by
          by_contra hcon
          exact hz fun h => by_contra fun hh => hcon ⟨h, hh⟩
        obtain ⟨hw, hW⟩ := exists_win (N := N) hz'
        exact ⟨_, CheckpointOutcome.jump he' hn' hw hW⟩

theorem rd_exists {N : ℕ} {t : Tab (n + 1)} {st : St n} : ∃ r, RoundOutcome N t st r := by
  have key : ∀ st1, Pre N t st st1 → ∃ r, RoundOutcome N t st r := by
    intro st1 h1
    cases hs : st1.step N t with
    | some st2 => exact ⟨_, RoundOutcome.step st1 st2 h1 hs⟩
    | none =>
      cases hf : t.fin st1.s
      · exact ⟨_, RoundOutcome.accept st1 h1 hs hf⟩
      · exact ⟨_, RoundOutcome.final st1 h1 hs hf⟩
  by_cases hm : st.m = t.q + 1
  · obtain ⟨o, ho⟩ := chk_exists (N := N) (t := t) (st := st)
    cases o with
    | none => exact ⟨_, RoundOutcome.stuck hm ho⟩
    | some st1 => exact key st1 (Or.inl ⟨hm, ho⟩)
  · exact key st (Or.inr ⟨hm, rfl⟩)

/-- The initial state. -/
def initSt (n : ℕ) : St n := St.mk 0 0 (Equiv.refl _) (fun _ => 1) false 1

theorem initSt_cfg (N n : ℕ) : (initSt n).cfg N = (0, fun _ => 1) := by
  refine Prod.ext rfl ?_
  funext h
  show (initSt n).lp N h = 1
  refine Fin.lastCases ?_ (fun j => ?_) h
  · rw [lp_last]; rfl
  · rw [lp_cast]; rfl

theorem initSt_inv {N : ℕ} {t : Tab (n + 1)} (hv : t.Valid) (hN : 1 ≤ N) :
    Inv N t (initSt n) := by
  refine ⟨hv.1, by show 0 ≤ t.q + 1; omega, by show 1 ≤ 2 * t.q + 2 + 0; omega,
    fun _ => hN, ⟨(0, fun _ => 1), hv.1, ?_⟩⟩
  show some ((0 : ℕ), fun _ : Fin (n + 1) => (1 : ℕ)) = some ((initSt n).cfg N)
  rw [initSt_cfg]

theorem initSt_reach (N : ℕ) (t : Tab (n + 1)) : Reach N t (initSt n) 0 := by
  show some ((0 : ℕ), fun _ : Fin (n + 1) => (1 : ℕ)) = some ((initSt n).cfg N)
  rw [initSt_cfg]

end Agafonov.Holzer.Alg
