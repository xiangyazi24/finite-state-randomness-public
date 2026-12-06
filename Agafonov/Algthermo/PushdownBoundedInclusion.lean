module
public import Agafonov.Algthermo.PushdownDimension
public import Agafonov.Algthermo.PushdownClassInclusion
public import Agafonov.Algthermo.FiniteTurnControl
@[expose] public section

/-! A stable singleton start can implement an early gambler without changing
its first wager or any subsequent defined snapshot. -/

namespace Agafonov.Algthermo.Storage

open scoped BigOperators ENNReal Classical
noncomputable section

private def firstTable (G : PushdownGambler) (q : Fin (G.states + 1))
    (a : Fin G.symbols) (e : Option Bit) :
    Option (Fin (G.states + 1) × List (Fin G.symbols)) :=
  Fin.cases (match e with
    | none => none
    | some b => (G.toPushdown.control.snapshot .early [b] 1).map
        (fun c => (c.state.succ, c.top :: c.tail)))
    (fun p => (G.table p a e).map (fun u => (u.1.succ, u.2))) q

private def stableEarly (G : PushdownGambler) : PushdownGambler where
  states := G.states + 1
  symbols := G.symbols
  start := ⟨0, G.start.top, []⟩
  table := firstTable G
  exclusive := by
    intro q a
    refine Fin.cases ?_ (fun p => ?_) q
    · simp [firstTable]
    · intro h b
      have h' : (G.table p a none).isSome = true := by
        simpa [firstTable] using h
      simp [firstTable, G.exclusive p a h' b]
  timing := .early
  start_late := by intro h; cases h
  bet q a := Fin.cases (G.bet G.start.state G.start.top) (fun p => G.bet p a) q

private def stableConfig (G : PushdownGambler) (c : G.toPushdown.Config) :
    (stableEarly G).toPushdown.Config :=
  ⟨c.state.succ, c.top, c.tail⟩

private theorem stable_start (G : PushdownGambler) :
    (stableEarly G).toPushdown.control.silent (stableEarly G).start = false := rfl

private theorem stable_silent (G : PushdownGambler) (c : G.toPushdown.Config) :
    (stableEarly G).toPushdown.control.silent (stableConfig G c) =
      G.toPushdown.control.silent c := by
  simp [stableEarly, stableConfig, Pushdown.control, firstTable]

private theorem stable_advance (G : PushdownGambler) (c : G.toPushdown.Config)
    (e : Option Bit) :
    (stableEarly G).toPushdown.control.advance (stableConfig G c) e =
      (G.toPushdown.control.advance c e).map (stableConfig G) := by
  cases ht : G.table c.state c.top e with
  | none =>
    simp [stableEarly, stableConfig, Pushdown.control, firstTable, ht]
    rfl
  | some p =>
    obtain ⟨q, l⟩ := p
    cases h : l ++ c.tail <;>
      simp [stableEarly, stableConfig, Pushdown.control, firstTable, ht, h] <;> erw [h] <;> rfl

private theorem stable_trace_one (G : PushdownGambler) (b : Bit) (v : Word) :
    (stableEarly G).toPushdown.control.trace (b :: v) 1 =
      (G.toPushdown.control.snapshot .early [b] 1).map
        (fun c => (stableConfig G c, 1)) := by
  cases h : G.toPushdown.control.snapshot .early [b] 1 with
  | none =>
    simp [Control.trace, stableEarly, stableConfig, Pushdown.control, firstTable]
    erw [h]
    simp [Option.bind]
  | some c =>
    simp [Control.trace, stableEarly, stableConfig, Pushdown.control, firstTable]
    erw [h]
    simp only [Option.map_some, Option.bind_some]
    have E : (c.top :: c.tail) ++ ([] : List (Fin G.symbols)) = c.top :: c.tail :=
      List.append_nil _
    erw [E]
    rfl

private theorem trace_rank_one {C : Type} (M : Control C) (w : Word)
    {t r : ℕ} {c : C} (h : M.trace w t = some (c,r)) (hr : 0 < r) :
    ∃ j ≤ t, ∃ d, M.trace w j = some (d,1) := by
  induction t generalizing r c with
  | zero =>
    have E : 0 = r := congrArg Prod.snd (Option.some.inj h)
    omega
  | succ t ih =>
    by_cases h1 : r = 1
    · exact ⟨t+1, le_rfl, c, h1 ▸ h⟩
    · obtain ⟨d,u,hd⟩ := M.trace_exists_before w (Nat.le_succ t) h
      have hu : 0 < u := by
        rcases M.trace_adjacent_cases w t d c u r hd h with H | H
        · have E := H.2.2
          omega
        · obtain ⟨_,_,_,_,E⟩ := H
          omega
      obtain ⟨j,hj,e,he⟩ := ih hd hu
      exact ⟨j,hj.trans (Nat.le_succ t),e,he⟩

private theorem no_early_snapshot {C : Type} (M : Control C) (w : Word) (r : ℕ)
    (h : ∀ t c, M.trace w t ≠ some (c,r)) :
    M.snapshot .early w r = none := by
  have hn : ¬ ∃ t, M.atSnapshot .early w r t := by
    rintro ⟨t,c,ht,_⟩
    exact h t c ht
  simp [Control.snapshot, Control.time, hn]

private theorem first_early_snapshot {C : Type} (M : Control C) (w : Word) (r : ℕ)
    {c : C} (h : M.snapshot .early w r = some c) :
    ∃ t, M.trace w t = some (c,r) ∧ ∀ j, M.atSnapshot .early w r j → t ≤ j := by
  obtain ⟨t, ht, ha⟩ := M.time_spec_of_snapshot_some .early w r (by simp [h])
  obtain ⟨z,hz,_⟩ := ha
  have E : (some z : Option C) = some c := by simpa [Control.snapshot,ht,hz] using h
  cases E
  let ex : ∃ j, M.atSnapshot .early w r j := ⟨t,c,hz,by simp⟩
  have E' : Nat.find ex = t := by simpa [Control.time,ex] using ht
  exact ⟨t, hz, fun j hj => E' ▸ Nat.find_min' ex hj⟩

private theorem early_snapshot_zero {C : Type} (M : Control C) (w : Word) :
    M.snapshot .early w 0 = some M.initial :=
  M.snapshot_eq_first_candidate .early w 0 0 _ rfl (by simp) (fun _ _ => Nat.zero_le _)

private theorem stable_trace_shift (G : PushdownGambler) (w : Word) (t : ℕ)
    (h : (stableEarly G).toPushdown.control.trace w 1 =
      (G.toPushdown.control.trace w t).map (fun p => (stableConfig G p.1,p.2))) (k : ℕ) :
    (stableEarly G).toPushdown.control.trace w (1+k) =
      (G.toPushdown.control.trace w (t+k)).map (fun p => (stableConfig G p.1,p.2)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ, Nat.add_succ, Control.trace, Control.trace, ih]
    cases ht : G.toPushdown.control.trace w (t+k) with
    | none => rfl
    | some p =>
      obtain ⟨c,r⟩ := p
      cases hs : G.toPushdown.control.silent c with
      | false =>
        cases hw : w[r]? with
        | none => simp [Option.bind, stable_silent, hs, hw]
        | some b =>
          cases ha : G.toPushdown.control.advance c (some b) <;>
            simp [Option.bind, stable_silent, hs, hw, stable_advance, ha]
      | true =>
        cases ha : G.toPushdown.control.advance c none <;>
          simp [Option.bind, stable_silent, hs, stable_advance, ha]

private theorem stable_snapshot (G : PushdownGambler) (b : Bit) (v : Word)
    (r : ℕ) (hr : 0 < r) :
    (stableEarly G).toPushdown.control.snapshot .early (b::v) r =
      (G.toPushdown.control.snapshot .early (b::v) r).map (stableConfig G) := by
  let M := G.toPushdown.control
  let H := (stableEarly G).toPushdown.control
  change H.snapshot .early (b::v) r = (M.snapshot .early (b::v) r).map _
  have hshort {j d} (h : M.trace (b::v) j = some (d,1)) : M.trace [b] j = some (d,1) :=
    M.trace_transfer_of_rank (b::v) [b] j d 1 h (by
      intro i hi
      have e : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      rfl)
  have hlong {j d} (h : M.trace [b] j = some (d,1)) : M.trace (b::v) j = some (d,1) :=
    M.trace_transfer_of_rank [b] (b::v) j d 1 h (by
      intro i hi
      have e : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
      subst i
      rfl)
  cases E : M.snapshot .early [b] 1 with
  | none =>
      have hs : M.snapshot .early (b::v) r = none := by
        apply no_early_snapshot
        intro j d h
        obtain ⟨i,_,e,he⟩ := trace_rank_one M (b::v) h hr
        have ht := hshort he
        have T : ∃ j, M.atSnapshot .early [b] 1 j := ⟨i,e,ht,by simp⟩
        obtain ⟨z,hz,_⟩ := Nat.find_spec T
        simp [Control.snapshot, Control.time, T, hz] at E
      rw [hs]
      apply no_early_snapshot
      intro j d h
      have hj : 1 ≤ j := by
        by_contra hn
        have hz : j = 0 := by omega
        subst j
        have ee : 0 = r := congrArg Prod.snd (Option.some.inj h)
        omega
      obtain ⟨e,u,he⟩ := H.trace_exists_before (b::v) hj h
      have hh := stable_trace_one G b v
      change H.trace (b::v) 1 = (M.snapshot .early [b] 1).map _ at hh
      simp [E,he] at hh
  | some c =>
      obtain ⟨t, htrace, hmin⟩ := first_early_snapshot M [b] 1 E
      have hc : M.trace (b::v) t = some (c,1) := hlong htrace
      have lower : ∀ j d, M.trace (b::v) j = some (d,r) → t ≤ j := by
        intro j d h
        obtain ⟨i,hi,e,he⟩ := trace_rank_one M (b::v) h hr
        exact (hmin i ⟨e, hshort he, by simp⟩).trans hi
      have h1 := stable_trace_one G b v
      change H.trace (b::v) 1 = (M.snapshot .early [b] 1).map _ at h1
      have sync : ∀ k, H.trace (b::v) (1+k) =
          (M.trace (b::v) (t+k)).map (fun p => (stableConfig G p.1,p.2)) := by
        apply stable_trace_shift
        change H.trace (b::v) 1 = (M.trace (b::v) t).map _
        rw [hc, h1, E]
        rfl
      cases S : M.snapshot .early (b::v) r with
      | none =>
        apply no_early_snapshot
        intro j d h
        have hj : 1 ≤ j := by
          by_contra hn
          have hz : j = 0 := by omega
          subst j
          have ee : 0 = r := congrArg Prod.snd (Option.some.inj h)
          omega
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
        rw [sync] at h
        cases ht' : M.trace (b::v) (t+k) with
        | none => simp [ht'] at h
        | some p =>
          have E' := congrArg Prod.snd (Option.some.inj (by simpa [ht'] using h) :
            (stableConfig G p.1,p.2) = (d,r))
          obtain ⟨j,hj,hm⟩ : ∃ j, M.time .early (b::v) r = some j ∧
              M.atSnapshot .early (b::v) r j := by
            have he' : p.2 = r := E'
            let ex : ∃ j, M.atSnapshot .early (b::v) r j := ⟨t+k,p.1, by simpa only [← he', Prod.mk.eta] using ht', by simp⟩
            exact ⟨Nat.find ex, by simp [Control.time,ex], Nat.find_spec ex⟩
          obtain ⟨z,hz,_⟩ := hm
          simp [Control.snapshot,hj,hz] at S
      | some d =>
        obtain ⟨j,hjtr,hjm⟩ := first_early_snapshot M (b::v) r S
        have hj' := lower _ _ hjtr
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj'
        simp only [Option.map_some]
        apply H.snapshot_eq_first_candidate .early _ r (1+k) _
        · simpa [hjtr] using sync k
        · simp
        · rintro l ⟨z,hz,_⟩
          have hl : 1 ≤ l := by
            by_contra hn
            have hh : l = 0 := by omega
            subst l
            have ee : 0 = r := congrArg Prod.snd (Option.some.inj hz)
            omega
          obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
          rw [sync] at hz
          cases hh : M.trace (b::v) (t+a) with
          | none => simp [hh] at hz
          | some p =>
            have E' := congrArg Prod.snd (Option.some.inj (by simpa [hh] using hz) :
              (stableConfig G p.1,p.2) = (z,r))
            have he' : p.2 = r := E'
            have hle := hjm (t+a) ⟨p.1,by simpa only [← he', Prod.mk.eta] using hh,by simp⟩
            omega

private theorem stable_defined (G : PushdownGambler) (w : Word) :
    (stableEarly G).toPushdown.control.Defined .early w ↔
      G.toPushdown.control.Defined .early w := by
  have E (r : ℕ) (hr : r ≤ w.length) :
      ((stableEarly G).toPushdown.control.snapshot .early w r).isSome =
      (G.toPushdown.control.snapshot .early w r).isSome := by
    cases r with
    | zero => simp [early_snapshot_zero]
    | succ r =>
      cases w with
      | nil => simp at hr
      | cons b v => simp [stable_snapshot G b v (r+1) (Nat.zero_lt_succ _)]
  exact ⟨fun h r hr => E r hr ▸ h r hr, fun h r hr => (E r hr).symm ▸ h r hr⟩

private theorem stable_mass (G : PushdownGambler) (ht : G.timing = .early) :
    (stableEarly G).wordMass = G.wordMass := by
  funext w
  unfold PushdownGambler.wordMass
  rw [ht]
  change mass (stableEarly G).toPushdown.control .early _ w =
    mass G.toPushdown.control .early _ w
  unfold mass
  rw [propext (stable_defined G w)]
  split
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i.val = 0
    · rw [hi, early_snapshot_zero, early_snapshot_zero]
      rfl
    · cases w with
      | nil => exact Fin.elim0 i
      | cons b v =>
        rw [stable_snapshot G b v i.val (by omega)]
        cases G.toPushdown.control.snapshot .early (b::v) i.val <;> rfl
  · rfl

/-- A single stable-start machine preserves every finite-word mass of an
early gambler, even if the original initial stack has several cells. -/
theorem earlyMassRealization (G : PushdownGambler) (ht : G.timing = .early) :
    ∃ H : PushdownGambler, H.InClass .early false ∧ H.wordMass = G.wordMass := by
  refine ⟨stableEarly G, ⟨rfl, ⟨stable_start G, ?_⟩, ?_⟩, stable_mass G ht⟩
  · exact ⟨(stableEarly G).start.state, G.start.top, 0, rfl⟩
  · intro h
    cases h

theorem earlyMassSubset : pdMasses .early true ⊆ pdMasses .early false := by
  rintro μ ⟨G,hG,rfl⟩
  obtain ⟨H, hH, he⟩ := earlyMassRealization G hG.1
  exact ⟨H, hH, he.symm⟩

theorem boundedMassSubset (τ : Timing) : pdMasses τ true ⊆ pdMasses τ false := by
  cases τ
  · exact earlyMassSubset
  · exact lateMassSubset

theorem boundedInclusion : boundedInclusionStatement := by
  intro x τ strong
  unfold pdDim dimension
  apply ENNReal.toReal_mono (pushdownExtendedDim_ne_top τ true strong x)
  unfold extendedDim
  apply sInf_le_sInf
  rintro v ⟨s, μ, hμ, hs, hwin, rfl⟩
  exact ⟨s, μ, boundedMassSubset τ hμ, hs, hwin, rfl⟩

end
end Agafonov.Algthermo.Storage
