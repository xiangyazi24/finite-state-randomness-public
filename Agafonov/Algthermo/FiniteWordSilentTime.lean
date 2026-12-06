module
public import Agafonov.Algthermo.PushdownBlockEntropy
@[expose] public section

/-! Linear-time amortization of silent pushdown closures by stack-height potential. -/

namespace Agafonov.Algthermo.Storage.FiniteWordPieces

open scoped BigOperators Classical

noncomputable section

theorem Control.trace_restart {C : Type}
    (M : Control C) (w : Word) (s r : ℕ) (c : C)
    (hs : M.trace w s = some (c,r)) :
    ∀ t : ℕ,
      M.trace w (s+t) =
        (({M with initial := c} : Control C).trace (w.drop r) t).map
          (fun z => (z.1,r+z.2)) := by
  let N : Control C := {M with initial := c}
  change ∀ t : ℕ, M.trace w (s+t) =
    (N.trace (w.drop r) t).map (fun z => (z.1,r+z.2))
  intro t
  induction t with
  | zero => exact hs
  | succ t ih =>
      change M.trace w ((s+t)+1) =
        (N.trace (w.drop r) (t+1)).map (fun z => (z.1,r+z.2))
      cases hp : N.trace (w.drop r) t with
      | none =>
          have hn : M.trace w (s+t) = none := by
            simpa only [hp, Option.map_none] using ih
          simp [Control.trace,hn,hp]
      | some z =>
          rcases z with ⟨d,u⟩
          have hn : M.trace w (s+t) = some (d,r+u) := by
            simpa only [hp, Option.map_some] using ih
          have hread : w[r+u]? = (w.drop r)[u]? :=
            List.getElem?_drop.symm
          simp only [Control.trace,hn,hp]
          change
            (if M.silent d then
              (M.advance d none).bind (fun f => some (f,r+u))
            else (w[r+u]?).bind
              (fun b => (M.advance d (some b)).bind
                (fun f => some (f,(r+u)+1)))) =
            (if M.silent d then
              (M.advance d none).bind (fun f => some (f,u))
            else ((w.drop r)[u]?).bind
              (fun b => (M.advance d (some b)).bind
                (fun f => some (f,u+1)))).map
                  (fun z => (z.1,r+z.2))
          rw [hread]
          by_cases hsil : M.silent d = true
          · simp only [ite_eq_left hsil]
            cases M.advance d none <;> rfl
          · simp only [ite_eq_right hsil]
            cases (w.drop r)[u]? with
            | none => rfl
            | some b =>
                simp only [Option.bind_some]
                cases M.advance d (some b) <;> rfl

/-- Expose the stack match, rather than rewriting inside the monadic
implementation of the pushdown transition. -/
private theorem silentTime_advance_match
    (M : Pushdown) (c : M.Config) (e : Option Bit) :
    M.control.advance c e =
      (match M.table c.state c.top e with
      | none => none
      | some v =>
          match v.2 ++ c.tail with
          | [] => none
          | a :: rest => some ⟨v.1, a, rest⟩) := by
  simp only [Pushdown.control]
  cases M.table c.state c.top e with
  | none => rfl
  | some v =>
      rcases v with ⟨q,l⟩
      rfl

/-- A successful transition on a local nonempty stack also succeeds
with an arbitrary untouched stack below it. -/
private theorem silentTime_extend_step
    (M : Pushdown) (c d : M.Config)
    (base : List (Fin M.symbols)) (e : Option Bit)
    (h : M.control.advance c e = some d) :
    M.control.advance (stackExtend M c base) e =
      some (stackExtend M d base) := by
  rw [silentTime_advance_match M c e] at h
  rw [silentTime_advance_match M (stackExtend M c base) e]
  change
    (match M.table c.state c.top e with
    | none => none
    | some v =>
        match v.2 ++ (c.tail ++ base) with
        | [] => none
        | a :: rest => some (⟨v.1,a,rest⟩ : M.Config)) =
      some (stackExtend M d base)
  generalize M.table c.state c.top e = out at h ⊢
  cases out with
  | none => cases h
  | some out =>
      rcases out with ⟨q,l⟩
      change
        (match l ++ c.tail with
        | [] => none
        | a :: rest => some (⟨q,a,rest⟩ : M.Config)) = some d at h
      change
        (match l ++ (c.tail ++ base) with
        | [] => none
        | a :: rest => some (⟨q,a,rest⟩ : M.Config)) =
          some (stackExtend M d base)
      rw [← List.append_assoc]
      generalize l ++ c.tail = stk at h ⊢
      cases stk with
      | nil => cases h
      | cons a rest =>
          have he : (⟨q,a,rest⟩ : M.Config) = d := Option.some.inj h
          subst d
          rfl

theorem localControl_trace_append
    (M : Pushdown) (q : Fin M.states) (a : Fin M.symbols)
    (lower : List (Fin M.symbols)) {t : ℕ} {c : M.Config}
    (h : (localControl M q a).trace [] t = some (c,0)) :
    ({M.control with initial := ⟨q,a,lower⟩} :
      Control M.Config).trace [] t =
        some (⟨c.state,c.top,c.tail ++ lower⟩,0) := by
  induction t generalizing c with
  | zero =>
      change some ((⟨q,a,[]⟩ : M.Config),0) = some (c,0) at h
      have hc : (⟨q,a,[]⟩ : M.Config) = c :=
        congrArg Prod.fst (Option.some.inj h)
      subst c
      rfl
  | succ t ih =>
      obtain ⟨d,r,hd⟩ := Control.trace_exists_before
        (localControl M q a) [] (Nat.le_succ t) h
      rcases Control.trace_adjacent_cases (localControl M q a) []
        t d c r 0 hd h with H | H
      · obtain ⟨hsil,ha,hr⟩ := H
        have hr0 : r = 0 := hr.symm
        subst r
        have hg := ih hd
        have ha' : M.control.advance d none = some c := ha
        have he := silentTime_extend_step M d c lower none ha'
        let N : Control M.Config := {M.control with initial := ⟨q,a,lower⟩}
        change N.trace [] t = some (stackExtend M d lower,0) at hg
        change N.trace [] (t+1) = some (stackExtend M c lower,0)
        have hs' : N.silent (stackExtend M d lower) = true := hsil
        have he' : N.advance (stackExtend M d lower) none =
            some (stackExtend M c lower) := he
        simp [Control.trace,hg,hs',he']
      · obtain ⟨_,_,_,_,hr⟩ := H
        omega

theorem silent_pop_append
    (M : Pushdown) (c : M.Config) (b : Fin M.symbols)
    (lower : List (Fin M.symbols))
    (hsilent : M.control.silent c = true)
    (hfail : M.control.advance c none = none) :
    c.tail = [] ∧ ∃ q' : Fin M.states,
      M.table c.state c.top none = some (q',[]) ∧
      M.control.advance
        ⟨c.state,c.top,c.tail ++ (b :: lower)⟩ none =
          some ⟨q',b,lower⟩ := by
  rcases c with ⟨q,a,tail⟩
  change (M.table q a none).isSome = true at hsilent
  rw [silentTime_advance_match M ⟨q,a,tail⟩ none] at hfail
  change
    (match M.table q a none with
    | none => none
    | some v =>
        match v.2 ++ tail with
        | [] => none
        | z :: rest => some (⟨v.1,z,rest⟩ : M.Config)) = none at hfail
  generalize htable : M.table q a none = out at hsilent hfail
  cases out with
  | none => cases hsilent
  | some out =>
      rcases out with ⟨p,l⟩
      change
        (match l ++ tail with
        | [] => none
        | z :: rest => some (⟨p,z,rest⟩ : M.Config)) = none at hfail
      have hnil : l ++ tail = [] := by
        generalize l ++ tail = stk at hfail
        cases stk with
        | nil => rfl
        | cons z rest => cases hfail
      obtain ⟨hl,ht⟩ := List.append_eq_nil_iff.mp hnil
      subst l
      subst tail
      refine ⟨rfl,p,rfl,?_⟩
      rw [silentTime_advance_match M ⟨q,a,[] ++ (b :: lower)⟩ none]
      change
        (match M.table q a none with
        | none => none
        | some v =>
            match v.2 ++ ([] ++ (b :: lower)) with
            | [] => none
            | z :: rest => some (⟨v.1,z,rest⟩ : M.Config)) =
          some ⟨p,b,lower⟩
      exact congrArg
        (fun out : Option (Fin M.states × List (Fin M.symbols)) =>
          match out with
          | none => (none : Option M.Config)
          | some v =>
              match v.2 ++ ([] ++ (b :: lower)) with
              | [] => none
              | z :: rest => some (⟨v.1,z,rest⟩ : M.Config)) htable

theorem local_terminal_before_closure
    (M : Pushdown) (c d : M.Config) (t : ℕ)
    (ht : (segmentControl M c).trace [] t = some (d,0))
    (hd : M.control.silent d = false) :
    ∃ u ≤ t, localTerminalAt M c.state c.top u := by
  classical
  by_contra hn
  have hrun : ∀ u ≤ t, ∃ z : M.Config,
      (localControl M c.state c.top).trace [] u = some (z,0) := by
    intro u
    induction u with
    | zero =>
        intro _
        exact ⟨⟨c.state,c.top,[]⟩,rfl⟩
    | succ u ih =>
        intro hu
        obtain ⟨z,hz⟩ := ih (by omega)
        have hsil : M.control.silent z = true := by
          cases hs : M.control.silent z with
          | false =>
              exact (hn ⟨u,by omega,z,hz,Or.inl hs⟩).elim
          | true => rfl
        cases ha : M.control.advance z none with
        | none => exact (hn ⟨u,by omega,z,hz,Or.inr ha⟩).elim
        | some f =>
            refine ⟨f,?_⟩
            have hs' : (localControl M c.state c.top).silent z = true := hsil
            have ha' : (localControl M c.state c.top).advance z none =
                some f := ha
            simp [Control.trace,hz,hs',ha']
  obtain ⟨z,hz⟩ := hrun t le_rfl
  have hg : (segmentControl M c).trace [] t =
      some (stackExtend M z c.tail,0) :=
    localControl_trace_append M c.state c.top c.tail hz
  have he : stackExtend M z c.tail = d :=
    congrArg Prod.fst (Option.some.inj (hg.symm.trans ht))
  have hs : M.control.silent z = false := by
    change M.control.silent (stackExtend M z c.tail) = false
    rw [he]
    exact hd
  exact hn ⟨t,le_rfl,z,hz,Or.inl hs⟩

/-- Two traces at the same read rank determine a restarted empty-word
trace on the intervening time interval. -/
private theorem silentTime_same_rank_restart {C : Type}
    (M : Control C) (w : Word) (s t r : ℕ) (c d : C)
    (hst : s ≤ t) (hs : M.trace w s = some (c,r))
    (ht : M.trace w t = some (d,r)) :
    ({M with initial := c} : Control C).trace [] (t-s) = some (d,0) := by
  let N : Control C := {M with initial := c}
  have H := Control.trace_restart M w s r c hs (t-s)
  rw [Nat.add_sub_of_le hst, ht] at H
  change some (d,r) =
    (N.trace (w.drop r) (t-s)).map (fun z => (z.1,r+z.2)) at H
  generalize hloc : N.trace (w.drop r) (t-s) = o at H
  cases o with
  | none => cases H
  | some z =>
      rcases z with ⟨f,u⟩
      have E : (d,r) = (f,r+u) := Option.some.inj H
      have hf : d = f := congrArg Prod.fst E
      have hu : r = r+u := congrArg Prod.snd E
      have hu0 : u = 0 := by omega
      subst f
      subst u
      change N.trace [] (t-s) = some (d,0)
      apply Control.trace_transfer_of_rank N (w.drop r) [] (t-s) d 0 hloc
      intro j hj
      omega

/-- A stable configuration in an empty-word trace is its last
defined configuration. -/
private theorem silentTime_stable_end {C : Type}
    (M : Control C) (u t : ℕ) (z d : C) (hu : u ≤ t)
    (hz : M.trace [] u = some (z,0))
    (ht : M.trace [] t = some (d,0))
    (hs : M.silent z = false) : t = u := by
  by_contra hne
  obtain ⟨f,r,hf⟩ := Control.trace_exists_before M []
    (show u+1 ≤ t by omega) ht
  have hnone : M.trace [] (u+1) = none := by
    simp [Control.trace,hz,hs]
  rw [hnone] at hf
  cases hf

theorem silent_closure_potential
    (M : Pushdown) (c d : M.Config) (t : ℕ)
    (ht : (segmentControl M c).trace [] t = some (d,0))
    (hd : M.control.silent d = false) :
    t + (localTimeBound M+1) * (d.tail.length+1) ≤
      (localTimeBound M+1) *
        (c.tail.length+1+localHeightBound M) := by
  induction t using Nat.strongRecOn generalizing c d with
  | ind t ih =>
      let A := localTimeBound M+1
      let H := localHeightBound M
      change t + A*(d.tail.length+1) ≤ A*(c.tail.length+1+H)
      obtain ⟨u,hu,z,hz,hterm⟩ :=
        local_terminal_before_closure M c d t ht hd
      have huB := localTerminalAt_time_le_bound M c.state c.top
        ⟨z,hz,hterm⟩
      have hg : (segmentControl M c).trace [] u =
          some (stackExtend M z c.tail,0) :=
        localControl_trace_append M c.state c.top c.tail hz
      by_cases hs : M.control.silent z = false
      · have hgs : (segmentControl M c).silent
            (stackExtend M z c.tail) = false := hs
        have htu := silentTime_stable_end (segmentControl M c) u t
          (stackExtend M z c.tail) d hu hg ht hgs
        have hcfg : stackExtend M z c.tail = d := by
          rw [htu] at ht
          exact congrArg Prod.fst (Option.some.inj (hg.symm.trans ht))
        have hh : z.tail.length+1 ≤ H :=
          localTerminal_height_le_bound M c.state c.top hz hterm
        have hheight : d.tail.length+1 =
            c.tail.length+(z.tail.length+1) := by
          rw [← hcfg]
          change (z.tail ++ c.tail).length+1 = _
          rw [List.length_append]
          omega
        have htime : u ≤ A := by
          dsimp only [A]
          omega
        rw [htu,hheight]
        calc
          _ ≤ A + A*(c.tail.length+H) :=
            Nat.add_le_add htime (Nat.mul_le_mul_left A
              (Nat.add_le_add_left hh c.tail.length))
          _ = _ := by ring
      · have hfail : M.control.advance z none = none := hterm.resolve_left hs
        have hsil : M.control.silent z = true := by
          cases h : M.control.silent z with
          | false => exact (hs h).elim
          | true => rfl
        have hut : u < t := by
          by_contra hnot
          have htu : t = u := by omega
          rw [htu] at ht
          have hcfg : stackExtend M z c.tail = d :=
            congrArg Prod.fst (Option.some.inj (hg.symm.trans ht))
          apply hs
          change M.control.silent (stackExtend M z c.tail) = false
          rw [hcfg]
          exact hd
        have hcases : c.tail = [] ∨
            ∃ b : Fin M.symbols, ∃ base : List (Fin M.symbols),
              c.tail = b :: base := by
          cases c.tail with
          | nil => exact Or.inl rfl
          | cons b base => exact Or.inr ⟨b,base,rfl⟩
        rcases hcases with htail | ⟨b,base,htail⟩
        · have hg' : (segmentControl M c).trace [] u = some (z,0) := by
            have he : stackExtend M z c.tail = z := by
              rcases z with ⟨q,a,l⟩
              simp [stackExtend,htail]
            rw [he] at hg
            exact hg
          have hs' : (segmentControl M c).silent z = true := hsil
          have ha' : (segmentControl M c).advance z none = none := hfail
          have hn : (segmentControl M c).trace [] (u+1) = none := by
            simp [Control.trace,hg',hs',ha']
          obtain ⟨f,r,hf⟩ := Control.trace_exists_before
            (segmentControl M c) [] (show u+1 ≤ t by omega) ht
          rw [hn] at hf
          cases hf
        · obtain ⟨_,q,_,hpop⟩ := silent_pop_append M z b base hsil hfail
          let c' : M.Config := ⟨q,b,base⟩
          have ha : M.control.advance (stackExtend M z c.tail) none =
              some c' := by
            rw [htail]
            exact hpop
          have hs' : (segmentControl M c).silent
              (stackExtend M z c.tail) = true := hsil
          have ha' : (segmentControl M c).advance
              (stackExtend M z c.tail) none = some c' := ha
          have hnext : (segmentControl M c).trace [] (u+1) =
              some (c',0) := by
            simp [Control.trace,hg,hs',ha']
          have hrest := silentTime_same_rank_restart (segmentControl M c)
            [] (u+1) t 0 c' d (by omega) hnext ht
          change (segmentControl M c').trace [] (t-(u+1)) =
            some (d,0) at hrest
          have hbound : (t-(u+1)) + A*(d.tail.length+1) ≤
              A*(base.length+1+H) :=
            ih (t-(u+1)) (by omega) c' d hrest hd
          have htime : u+1 ≤ A := by
            dsimp only [A]
            omega
          calc
            t + A*(d.tail.length+1) =
                (u+1)+((t-(u+1))+A*(d.tail.length+1)) := by omega
            _ ≤ A + A*(base.length+1+H) := Nat.add_le_add htime hbound
            _ = A*(c.tail.length+1+H) := by
              rw [htail]
              change A + A*(base.length+1+H) =
                A*((base.length+1)+1+H)
              ring

/-- The least time with a given read rank is available whenever a
defined trace at that rank is available. -/
private theorem silentTime_first_rank {C : Type}
    (M : Control C) (w : Word) (t r : ℕ) (c : C)
    (ht : M.trace w t = some (c,r)) :
    ∃ s ≤ t, ∃ d : C, M.trace w s = some (d,r) ∧
      ∀ v f, M.trace w v = some (f,r) → s ≤ v := by
  classical
  have hex : ∃ j, ∃ d : C, M.trace w j = some (d,r) := ⟨t,c,ht⟩
  obtain ⟨d,hd⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, Nat.find_min' hex ⟨c,ht⟩, d, hd,
    fun v f hf => Nat.find_min' hex ⟨f,hf⟩⟩

theorem early_read_decomposition
    (M : Pushdown) (w : Word) (r t : ℕ) (c : M.Config)
    (hc : M.control.trace w t = some (c,r+1))
    (hfirst : ∀ s d,
      M.control.trace w s = some (d,r+1) → t ≤ s) :
    ∃ (s u : ℕ) (d e : M.Config) (b : Bit),
      s ≤ u ∧ t = u+1 ∧
      M.control.trace w s = some (d,r) ∧
      (∀ v f, M.control.trace w v = some (f,r) → s ≤ v) ∧
      (segmentControl M d).trace [] (u-s) = some (e,0) ∧
      M.control.silent e = false ∧
      w[r]? = some b ∧ M.control.advance e (some b) = some c := by
  cases t with
  | zero =>
      have hr := Control.trace_read_le_time M.control w 0 c (r+1) hc
      omega
  | succ u =>
      obtain ⟨e,j,he⟩ := Control.trace_exists_before M.control w
        (Nat.le_succ u) hc
      rcases Control.trace_adjacent_cases M.control w u e c j (r+1)
        he hc with H | H
      · have hj : j = r+1 := H.2.2.symm
        subst j
        have hle := hfirst u e he
        omega
      · obtain ⟨hsil,b,hb,ha,hr⟩ := H
        have hj : j = r := by omega
        subst j
        obtain ⟨s,hsu,d,hsd,hmin⟩ :=
          silentTime_first_rank M.control w u r e he
        have hrest : (segmentControl M d).trace [] (u-s) = some (e,0) :=
          silentTime_same_rank_restart M.control w s u r d e hsu hsd he
        exact ⟨s,u,d,e,b,hsu,rfl,hsd,hmin,hrest,hsil,hb,ha⟩

theorem early_trace_potential
    (M : Pushdown) (w : Word) (r t : ℕ) (c : M.Config)
    (hc : M.control.trace w t = some (c,r))
    (hfirst : ∀ s d,
      M.control.trace w s = some (d,r) → t ≤ s) :
    let A := localTimeBound M+1
    let H := localHeightBound M
    let L := replacementBound M
    t + A*(c.tail.length+1) ≤
      A*(M.start.tail.length+1) +
        r*(1+A*(H+L)) := by
  induction r generalizing t c with
  | zero =>
      have hi : M.control.trace w 0 = some (M.start,0) := rfl
      have ht0 : t = 0 := by
        have h := hfirst 0 M.start hi
        omega
      subst t
      have he : M.start = c :=
        congrArg Prod.fst (Option.some.inj (hi.symm.trans hc))
      subst c
      simp
  | succ r ih =>
      obtain ⟨s,u,d,e,b,hsu,htu,hs,hmin,hclosure,hstable,_,hadv⟩ :=
        early_read_decomposition M w r t c hc hfirst
      let A := localTimeBound M+1
      let H := localHeightBound M
      let L := replacementBound M
      change t + A*(c.tail.length+1) ≤
        A*(M.start.tail.length+1)+(r+1)*(1+A*(H+L))
      have hI : s + A*(d.tail.length+1) ≤
          A*(M.start.tail.length+1)+r*(1+A*(H+L)) :=
        ih s d hs hmin
      have hC : (u-s) + A*(e.tail.length+1) ≤ A*(d.tail.length+1+H) :=
        silent_closure_potential M d e (u-s) hclosure hstable
      have hC' : (u-s) + A*(e.tail.length+1) ≤
          A*(d.tail.length+1)+A*H := by
        rw [← Nat.mul_add A (d.tail.length+1) H]
        exact hC
      have hS := Nat.mul_le_mul_left A (advance_height_le M e c (some b) hadv)
      have hS' : A*(c.tail.length+1) ≤ A*(e.tail.length+1)+A*L := by
        change A*(c.tail.length+1) ≤ A*(e.tail.length+1+L) at hS
        rw [← Nat.mul_add A (e.tail.length+1) L]
        exact hS
      have hR : (r+1)*(1+A*(H+L)) =
          r*(1+A*(H+L))+1+A*H+A*L := by ring
      rw [hR]
      omega

def pushdownTimeCoefficient (G : PushdownGambler) : ℕ :=
  let M := G.toPushdown
  let A := localTimeBound M+1
  let H := localHeightBound M
  let L := replacementBound M
  A*(G.start.tail.length+1+H) + (1+A*(H+L))

theorem snapshotClock_le_explicit
    (G : PushdownGambler) (w : Word)
    (hd : G.toPushdown.control.Defined G.timing w) :
    let M := G.toPushdown
    let A := localTimeBound M+1
    let H := localHeightBound M
    let L := replacementBound M
    snapshotClock G w w.length ≤
      A*(G.start.tail.length+1+H) +
        w.length*(1+A*(H+L)) := by
  let M := G.toPushdown
  let A := localTimeBound M+1
  let H := localHeightBound M
  let L := replacementBound M
  let t := snapshotClock G w w.length
  change t ≤ A*(G.start.tail.length+1+H)+w.length*(1+A*(H+L))
  obtain ⟨⟨d,hdt,hstable⟩,hmin⟩ :=
    snapshotClock_first G w w.length le_rfl hd
  have ht : M.control.trace w t = some (d,w.length) := hdt
  obtain ⟨s,hst,c,hcs,hfirst⟩ :=
    silentTime_first_rank M.control w t w.length d ht
  have hE : s + A*(c.tail.length+1) ≤
      A*(G.start.tail.length+1)+w.length*(1+A*(H+L)) :=
    early_trace_potential M w w.length s c hcs hfirst
  have hR : A*(G.start.tail.length+1+H) =
      A*(G.start.tail.length+1)+A*H := by ring
  rw [hR]
  by_cases hl : G.timing = .late
  · have hclosure : (segmentControl M c).trace [] (t-s) = some (d,0) :=
      silentTime_same_rank_restart M.control w s t w.length c d hst hcs ht
    have hC : (t-s) + A*(d.tail.length+1) ≤ A*(c.tail.length+1+H) :=
      silent_closure_potential M c d (t-s) hclosure (hstable hl)
    have hC' : (t-s) + A*(d.tail.length+1) ≤
        A*(c.tail.length+1)+A*H := by
      rw [← Nat.mul_add A (c.tail.length+1) H]
      exact hC
    omega
  · have hts : t ≤ s :=
      hmin s ⟨c,hcs,fun h => False.elim (hl h)⟩
    omega

theorem snapshotClock_le_linear
    (G : PushdownGambler) (w : Word)
    (hd : G.toPushdown.control.Defined G.timing w) :
    snapshotClock G w w.length ≤
      pushdownTimeCoefficient G * (w.length+1) := by
  let B := (localTimeBound G.toPushdown+1) *
    (G.start.tail.length+1+localHeightBound G.toPushdown)
  let D := 1+(localTimeBound G.toPushdown+1) *
    (localHeightBound G.toPushdown+replacementBound G.toPushdown)
  have h : snapshotClock G w w.length ≤ B+w.length*D :=
    snapshotClock_le_explicit G w hd
  change snapshotClock G w w.length ≤ (B+D)*(w.length+1)
  have hB : B ≤ B*(w.length+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hD : w.length*D ≤ D*(w.length+1) := by
    rw [Nat.mul_comm w.length D,Nat.mul_add,Nat.mul_one]
    omega
  calc
    _ ≤ B+w.length*D := h
    _ ≤ B*(w.length+1)+D*(w.length+1) := Nat.add_le_add hB hD
    _ = _ := by ring

theorem linearTime : linearTimeStatement := by
  intro G
  exact ⟨pushdownTimeCoefficient G, snapshotClock_le_linear G⟩

end
end Agafonov.Algthermo.Storage.FiniteWordPieces
