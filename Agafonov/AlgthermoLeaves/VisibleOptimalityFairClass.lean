module
public import Agafonov.Algthermo.StorageAlternatives
@[expose] public section

/-!
# Fair visible gamblers

A distinguished bottom symbol is necessary: the transition table sees
the state, top symbol and input, but not the remainder of the stack.
-/

namespace Agafonov.Algthermo.Storage

/-- The fair rational wager on the binary alphabet. -/
def fairVisibleWager : Wager where
  weight := fun _ => (1 / 2 : ℚ)
  nonneg := by
    intro b
    norm_num
  total := by
    rw [Fin.sum_univ_two]
    norm_num

/-- A one-state visible transition table with a separate bottom symbol. -/
def fairVisibleTable (action : Bit → StackAction) :
    Fin 1 → Fin 2 → Option Bit → Option (Fin 1 × List (Fin 2)) :=
  fun _ top input =>
    match input with
    | none => none
    | some b =>
        match action b with
        | .call => some (0, [1, top])
        | .ret => if top = 0 then some (0, [0]) else some (0, [])
        | .internal => some (0, [top])

/-- The fair gambler never empties its stack and distinguishes its bottom cell. -/
def fairVisibleGambler (action : Bit → StackAction) : PushdownGambler where
  states := 1
  symbols := 2
  start := ⟨0, 0, []⟩
  table := fairVisibleTable action
  exclusive := by
    intro q top h b
    have hfalse : False := by
      simp [fairVisibleTable] at h
    exact hfalse.elim
  timing := .early
  start_late := by
    intro h
    cases h
  bet := fun _ _ => fairVisibleWager

private def fairVisibleStackShape
    (c : StackConfig (Fin 1) (Fin 2)) : Prop :=
  ∃ n : ℕ, c.top :: c.tail = List.replicate n (1 : Fin 2) ++ [0]

private theorem fairVisibleStackShape_bottom
    {c : StackConfig (Fin 1) (Fin 2)}
    (hc : fairVisibleStackShape c) :
    (c.top = 0) ↔ c.tail = [] := by
  rcases hc with ⟨n, hs⟩
  constructor
  · intro htop
    cases n with
    | zero =>
        have hs' : c.top :: c.tail = [0] := by
          simpa using hs
        exact (List.cons.inj hs').2
    | succ n =>
        have hs' :
            c.top :: c.tail =
              (1 : Fin 2) :: (List.replicate n (1 : Fin 2) ++ [0]) := by
          simpa [List.replicate_succ] using hs
        have hhead : c.top = 1 := (List.cons.inj hs').1
        have hne : (1 : Fin 2) ≠ 0 := by decide
        exact False.elim (hne (hhead.symm.trans htop))
  · intro htail
    have hlen : c.tail.length + 1 = n + 1 := by
      have h := congrArg List.length hs
      simpa only [List.length_cons, List.length_append,
        List.length_replicate, List.length_nil] using h
    have htail_len : c.tail.length = 0 := by
      simp [htail]
    have hn : n = 0 := by
      omega
    subst n
    have hs' : c.top :: c.tail = [0] := by
      simpa using hs
    exact (List.cons.inj hs').1

private theorem fairVisible_advance_shape
    (action : Bit → StackAction)
    {c : StackConfig (Fin 1) (Fin 2)}
    (hc : fairVisibleStackShape c) (b : Bit) :
    ∃ d : StackConfig (Fin 1) (Fin 2),
      (fairVisibleGambler action).toPushdown.control.advance c (some b) =
        some d ∧
      fairVisibleStackShape d := by
  rcases hc with ⟨n, hs⟩
  cases hact : action b with
  | call =>
      refine ⟨⟨0, 1, c.top :: c.tail⟩, ?_, ?_⟩
      · simp only [Pushdown.control, fairVisibleGambler, fairVisibleTable, hact]
        rfl
      · refine ⟨n + 1, ?_⟩
        simpa [List.replicate_succ] using
          congrArg (fun xs : List (Fin 2) => (1 : Fin 2) :: xs) hs
  | ret =>
      cases n with
      | zero =>
          have hs' : c.top :: c.tail = [0] := by
            simpa using hs
          have htop : c.top = 0 := (List.cons.inj hs').1
          have htail : c.tail = [] := (List.cons.inj hs').2
          refine ⟨⟨0, 0, []⟩, ?_, ?_⟩
          · simp only [Pushdown.control, fairVisibleGambler, fairVisibleTable, hact]
            rw [htop, htail]
            rfl
          · exact ⟨0, by simp⟩
      | succ n =>
          have hs' :
              c.top :: c.tail =
                (1 : Fin 2) :: (List.replicate n (1 : Fin 2) ++ [0]) := by
            simpa [List.replicate_succ] using hs
          have htop : c.top = 1 := (List.cons.inj hs').1
          have htail :
              c.tail = List.replicate n (1 : Fin 2) ++ [0] :=
            (List.cons.inj hs').2
          cases n with
          | zero =>
              have htail' : c.tail = [0] := by
                simpa using htail
              refine ⟨⟨0, 0, []⟩, ?_, ?_⟩
              · simp only [Pushdown.control, fairVisibleGambler, fairVisibleTable, hact]
                rw [htop, htail']
                rfl
              · exact ⟨0, by simp⟩
          | succ n =>
              have htail' :
                  c.tail =
                    (1 : Fin 2) :: (List.replicate n (1 : Fin 2) ++ [0]) := by
                simpa [List.replicate_succ] using htail
              refine
                ⟨⟨0, 1, List.replicate n (1 : Fin 2) ++ [0]⟩, ?_, ?_⟩
              · simp only [Pushdown.control, fairVisibleGambler, fairVisibleTable, hact]
                rw [htop, htail']
                rfl
              · refine ⟨n + 1, ?_⟩
                simp [List.replicate_succ]
  | internal =>
      refine ⟨⟨0, c.top, c.tail⟩, ?_, ?_⟩
      · simp only [Pushdown.control, fairVisibleGambler, fairVisibleTable, hact]
        rfl
      · exact ⟨n, hs⟩

private theorem fairVisible_trace_invariant
    (action : Bit → StackAction) (w : Word) :
    ∀ (t : ℕ) (c : StackConfig (Fin 1) (Fin 2)) (r : ℕ),
      (fairVisibleGambler action).toPushdown.control.trace w t =
        some (c, r) →
      r = t ∧ fairVisibleStackShape c := by
  let M : Control (StackConfig (Fin 1) (Fin 2)) :=
    (fairVisibleGambler action).toPushdown.control
  change ∀ (t : ℕ) (c : StackConfig (Fin 1) (Fin 2)) (r : ℕ),
    M.trace w t = some (c, r) →
      r = t ∧ fairVisibleStackShape c
  intro t
  induction t with
  | zero =>
      intro c r h
      change some (M.initial, 0) = some (c, r) at h
      have hpair := Option.some.inj h
      rcases hpair with ⟨rfl, rfl⟩
      exact ⟨rfl, ⟨0, rfl⟩⟩
  | succ t ih =>
      intro c r h
      cases hprev : M.trace w t with
      | none =>
          simp [Control.trace, hprev] at h
      | some p =>
          rcases p with ⟨c₀, r₀⟩
          have hp := ih c₀ r₀ hprev
          have hsil : M.silent c₀ = false := by
            simp [M, Pushdown.control, fairVisibleGambler, fairVisibleTable]
          cases hword : w[r₀]? with
          | none =>
              simp [Control.trace, hprev, hsil, hword] at h
          | some b =>
              obtain ⟨d, had, hdshape⟩ :=
                fairVisible_advance_shape action hp.2 b
              have hstep : M.advance c₀ (some b) = some d := had
              have htrace' : M.trace w (t + 1) = some (d, r₀ + 1) := by
                simp [Control.trace, hprev, hsil, hword, hstep]
              have hpair := Option.some.inj (htrace'.symm.trans h)
              rcases hpair with ⟨rfl, rfl⟩
              exact ⟨by omega, hdshape⟩

private theorem fairVisible_trace_exists
    (action : Bit → StackAction) (w : Word) :
    ∀ (t : ℕ), t ≤ w.length →
      ∃ c : StackConfig (Fin 1) (Fin 2),
        (fairVisibleGambler action).toPushdown.control.trace w t =
          some (c, t) := by
  let M : Control (StackConfig (Fin 1) (Fin 2)) :=
    (fairVisibleGambler action).toPushdown.control
  change ∀ (t : ℕ), t ≤ w.length →
    ∃ c : StackConfig (Fin 1) (Fin 2), M.trace w t = some (c, t)
  intro t
  induction t with
  | zero =>
      intro _
      exact ⟨M.initial, rfl⟩
  | succ t ih =>
      intro ht
      have ht' : t ≤ w.length := by omega
      obtain ⟨c, hc⟩ := ih ht'
      have hshape : fairVisibleStackShape c :=
        (fairVisible_trace_invariant action w t c t hc).2
      have hlt : t < w.length := by omega
      have hword : w[t]? = some w[t] :=
        List.getElem?_eq_getElem hlt
      obtain ⟨d, had, _hshape⟩ :=
        fairVisible_advance_shape action hshape (w[t])
      refine ⟨d, ?_⟩
      have hsil : M.silent c = false := by
        simp [M, Pushdown.control, fairVisibleGambler, fairVisibleTable]
      have hstep : M.advance c (some (w[t])) = some d := had
      simp [Control.trace, hc, hsil, hword, hstep]

private theorem fairVisible_snapshot_some
    (action : Bit → StackAction) (w : Word) (r : ℕ)
    (hr : r ≤ w.length) :
    ((fairVisibleGambler action).toPushdown.control.snapshot
      .early w r).isSome = true := by
  classical
  let M : Control (StackConfig (Fin 1) (Fin 2)) :=
    (fairVisibleGambler action).toPushdown.control
  obtain ⟨c, htrace⟩ := fairVisible_trace_exists action w r hr
  have hAt : M.atSnapshot .early w r r := by
    exact ⟨c, htrace, by intro h; cases h⟩
  let hex : ∃ t, M.atSnapshot .early w r t := ⟨r, hAt⟩
  rcases Nat.find_spec hex with ⟨c', hc', _⟩
  change (M.snapshot .early w r).isSome = true
  simp [Control.snapshot, Control.time, hex, hc']

private theorem fairVisible_defined
    (action : Bit → StackAction) (w : Word) :
    (fairVisibleGambler action).toPushdown.control.Defined .early w := by
  intro r hr
  exact fairVisible_snapshot_some action w r hr

/-- The fair construction obeys the selected visible stack action. -/
theorem fairVisibleGambler_visible (action : Bit → StackAction) :
    Visible action (fairVisibleGambler action) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro q a
    change Fin 1 at q
    change Fin 2 at a
    change fairVisibleTable action q a none = none
    rfl
  · intro w t r c b q v htrace htable
    change StackConfig (Fin 1) (Fin 2) at c
    change Fin 1 at q
    change List (Fin 2) at v
    have hshape : fairVisibleStackShape c :=
      (fairVisible_trace_invariant action w t c r htrace).2
    change fairVisibleTable action c.state c.top (some b) = some (q, v) at htable
    cases hact : action b with
    | call =>
        have htable' := htable
        simp only [fairVisibleTable, hact] at htable'
        have hpair := Option.some.inj htable'
        have hv : v = [(1 : Fin 2), c.top] :=
          (congrArg Prod.snd hpair).symm
        exact ⟨(1 : Fin 2), hv⟩
    | ret =>
        have htable' := htable
        simp only [fairVisibleTable, hact] at htable'
        have hbottom : c.top = 0 ↔ c.tail = [] :=
          fairVisibleStackShape_bottom hshape
        by_cases htail : c.tail = []
        · have htop : c.top = 0 := hbottom.mpr htail
          rw [ite_eq_left htop] at htable'
          have hpair := Option.some.inj htable'
          have hv : v = [(0 : Fin 2)] :=
            (congrArg Prod.snd hpair).symm
          simpa [htail, htop, fairVisibleGambler] using hv
        · have htop : c.top ≠ 0 := by
            intro htop
            exact htail (hbottom.mp htop)
          rw [ite_eq_right htop] at htable'
          have hpair := Option.some.inj htable'
          have hv : v = [] := (congrArg Prod.snd hpair).symm
          cases htail' : c.tail with
          | nil => exact False.elim (htail htail')
          | cons a tail => simpa [htail', fairVisibleGambler] using hv
    | internal =>
        have htable' := htable
        simp only [fairVisibleTable, hact] at htable'
        have hpair := Option.some.inj htable'
        exact (congrArg Prod.snd hpair).symm

/-- Its mass is the uniform binary word probability on every finite word. -/
theorem fairVisibleGambler_wordMass (action : Bit → StackAction)
    (w : Word) :
    (fairVisibleGambler action).wordMass w =
      (1 / 2 : ℝ) ^ w.length := by
  let G : PushdownGambler := fairVisibleGambler action
  have hdef : G.toPushdown.control.Defined .early w :=
    fairVisible_defined action w
  have hweight (r : Fin w.length) :
      ((G.toPushdown.control.snapshot .early w r.val).map
        (fun _ => ((1 / 2 : ℚ) : ℝ))).getD 0 = (1 / 2 : ℝ) := by
    have hs :=
      fairVisible_snapshot_some action w r.val (Nat.le_of_lt r.isLt)
    cases h : G.toPushdown.control.snapshot .early w r.val with
    | none =>
        rw [h] at hs
        cases hs
    | some c =>
        norm_num [h]
  change
    mass G.toPushdown.control .early (fun _ => fairVisibleWager) w =
      (1 / 2 : ℝ) ^ w.length
  unfold mass
  rw [ite_eq_left hdef]
  calc
    (∏ r : Fin w.length,
        ((G.toPushdown.control.snapshot .early w r.val).map
          (fun c => ((fairVisibleWager.weight (w.get r) : ℚ) : ℝ))).getD 0)
        = ∏ r : Fin w.length, (1 / 2 : ℝ) := by
          apply Finset.prod_congr rfl
          intro r hr
          simpa [fairVisibleWager] using hweight r
    _ = (1 / 2 : ℝ) ^ w.length := by simp

end Agafonov.Algthermo.Storage
