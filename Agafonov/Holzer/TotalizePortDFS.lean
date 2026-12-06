module
public import Agafonov.Holzer.Machine
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sigma
@[expose] public section

/-! Stackless reverse DFS. The bound counts calls of Phase.step (not states).
    The ghost predecessor is only used in proofs, never in the DFS machine. -/

namespace PortDFS

universe u

structure PortGraph (V : Type u) (b : ℕ) where
  succ : V → Option V
  child : V → Fin b → Option V
  up : V → Option (V × Fin b)
  port_iff : ∀ x i y, child x i = some y ↔ up y = some (x, i)
  succ_up : ∀ y, succ y = (up y).map Prod.fst

variable {V : Type u} {b : ℕ}

namespace PortGraph

variable (G : PortGraph V b)

/-- Forward iteration, including failure if a blocked vertex is passed. -/
def iter : ℕ → V → Option V
  | 0, x => some x
  | n + 1, x => (iter n x).bind G.succ

@[simp] theorem iter_zero (x : V) : G.iter 0 x = some x := rfl

@[simp] theorem iter_one (x : V) : G.iter 1 x = G.succ x := rfl

theorem iter_add (m n : ℕ) (x : V) :
    G.iter (m + n) x = (G.iter m x).bind (G.iter n) := by
  induction n with
  | zero =>
    cases G.iter m x <;> simp [iter]
  | succ n ih =>
    rw [Nat.add_succ, iter, ih]
    cases G.iter m x <;> rfl

theorem iter_succ_first (n : ℕ) (x : V) :
    G.iter (n + 1) x = (G.succ x).bind (G.iter n) := by
  simpa only [Nat.add_comm 1 n, iter_one] using G.iter_add 1 n x

def Basin (r : V) : Set V := {x | ∃ n, G.iter n x = some r}

@[simp] theorem mem_basin_self (x : V) : x ∈ G.Basin x :=
  ⟨0, rfl⟩

theorem child_succ {x y : V} {i : Fin b}
    (h : G.child x i = some y) : G.succ y = some x := by
  rw [G.succ_up, (G.port_iff x i y).mp h]
  rfl

theorem up_of_succ {x y : V} (h : G.succ y = some x) :
    ∃ i : Fin b, G.up y = some (x, i) := by
  cases hu : G.up y with
  | none =>
    have hs := G.succ_up y
    rw [h, hu] at hs
    cases hs
  | some p =>
    rcases p with ⟨z, i⟩
    have hs : z = x := by
      simpa [G.succ_up, hu] using h
    subst z
    exact ⟨i, rfl⟩

theorem up_none_of_blocked {r : V} (hr : G.succ r = none) :
    G.up r = none := by
  cases hu : G.up r with
  | none => rfl
  | some p =>
    have hs := G.succ_up r
    rw [hr, hu] at hs
    cases hs

theorem iter_none_of_blocked {r : V} (hr : G.succ r = none)
    {n : ℕ} (hn : 0 < n) : G.iter n r = none := by
  cases n with
  | zero => omega
  | succ n => rw [G.iter_succ_first, hr]; rfl

/-- The time of arrival at a blocked vertex is unique. -/
theorem hit_unique {r x : V} (hr : G.succ r = none)
    {m n : ℕ} (hm : G.iter m x = some r)
    (hn : G.iter n x = some r) : m = n := by
  have not_lt : ∀ (a c : ℕ), G.iter a x = some r →
      G.iter c x = some r → ¬ a < c := by
    intro a c ha hc hlt
    have hEq : c = a + (c - a) := by omega
    have hz := G.iter_none_of_blocked hr (n := c - a) (by omega)
    rw [hEq, G.iter_add, ha] at hc
    change G.iter (c - a) r = some r at hc
    rw [hz] at hc
    cases hc
  have h₁ := not_lt m n hm hn
  have h₂ := not_lt n m hn hm
  omega

theorem basin_child {r x y : V} {i : Fin b}
    (hx : x ∈ G.Basin r) (hc : G.child x i = some y) :
    y ∈ G.Basin r := by
  rcases hx with ⟨n, hn⟩
  refine ⟨n + 1, ?_⟩
  rw [G.iter_succ_first, G.child_succ hc]
  exact hn

theorem basin_up {r x p : V} {i : Fin b} (hr : G.succ r = none)
    (hx : x ∈ G.Basin r) (hu : G.up x = some (p, i)) :
    p ∈ G.Basin r := by
  rcases hx with ⟨n, hn⟩
  cases n with
  | zero =>
    have he : x = r := Option.some.inj hn
    subst x
    have hnone := G.up_none_of_blocked hr
    rw [hnone] at hu
    cases hu
  | succ n =>
    refine ⟨n, ?_⟩
    rw [G.iter_succ_first, G.succ_up, hu] at hn
    exact hn

theorem basin_up_exists {r x : V} (_hr : G.succ r = none)
    (hx : x ∈ G.Basin r) (hne : x ≠ r) :
    ∃ p i, G.up x = some (p, i) ∧ p ∈ G.Basin r := by
  rcases hx with ⟨n, hn⟩
  cases n with
  | zero => exact (hne (Option.some.inj hn)).elim
  | succ n =>
    rw [G.iter_succ_first] at hn
    cases hs : G.succ x with
    | none =>
      rw [hs] at hn
      cases hn
    | some p =>
      rw [hs] at hn
      obtain ⟨i, hu⟩ := G.up_of_succ hs
      exact ⟨p, i, hu, ⟨n, hn⟩⟩

/-- All descendants of a child are descendants of its parent. -/
theorem basin_subset_child {x y : V} {i : Fin b}
    (hc : G.child x i = some y) : G.Basin y ⊆ G.Basin x := by
  intro z hz
  rcases hz with ⟨n, hn⟩
  refine ⟨n + 1, ?_⟩
  rw [G.iter_add, hn]
  change G.iter 1 y = some x
  rw [iter_one, G.child_succ hc]

/-- A child subtree cannot contain its parent in the basin of a sink. -/
theorem not_mem_child_basin {r x y : V} {i : Fin b}
    (hr : G.succ r = none) (hx : x ∈ G.Basin r)
    (hc : G.child x i = some y) : x ∉ G.Basin y := by
  intro hxy
  rcases hxy with ⟨n, hn⟩
  rcases hx with ⟨t, ht⟩
  have hcyc : G.iter (n + 1) x = some x := by
    rw [G.iter_add, hn]
    change G.iter 1 y = some x
    rw [iter_one, G.child_succ hc]
  have hhit : G.iter ((n + 1) + t) x = some r := by
    rw [G.iter_add, hcyc]
    exact ht
  have he := G.hit_unique hr hhit ht
  omega

/-- Last-edge decomposition, valid even when x is not blocked. -/
theorem basin_cases {x z : V} (hz : z ∈ G.Basin x) :
    z = x ∨ ∃ (i : Fin b) (y : V),
      G.child x i = some y ∧ z ∈ G.Basin y := by
  rcases hz with ⟨n, hn⟩
  cases n with
  | zero => exact Or.inl (Option.some.inj hn)
  | succ n =>
    cases hi : G.iter n z with
    | none =>
      simp [iter, hi] at hn
    | some y =>
      have hs : G.succ y = some x := by simpa [iter, hi] using hn
      obtain ⟨i, hu⟩ := G.up_of_succ hs
      exact Or.inr ⟨i, y, (G.port_iff x i y).mpr hu, ⟨n, hi⟩⟩

variable [Fintype V]

noncomputable def basinFinset (r : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => x ∈ G.Basin r)

@[simp] theorem mem_basinFinset {r x : V} :
    x ∈ G.basinFinset r ↔ x ∈ G.Basin r := by
  classical
  simp [basinFinset]

theorem basin_card_le (r : V) : (G.basinFinset r).card ≤ Fintype.card V := by
  classical
  have h := Finset.card_le_card (Finset.subset_univ (G.basinFinset r))
  simpa using h

theorem child_card_lt {r x y : V} {i : Fin b}
    (hr : G.succ r = none) (hx : x ∈ G.Basin r)
    (hc : G.child x i = some y) :
    (G.basinFinset y).card < (G.basinFinset x).card := by
  classical
  have hsub : G.basinFinset y ⊆ G.basinFinset x := by
    intro z hz
    exact G.mem_basinFinset.mpr
      (G.basin_subset_child hc (G.mem_basinFinset.mp hz))
  by_contra h
  have he := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hm : x ∈ G.basinFinset x := G.mem_basinFinset.mpr (G.mem_basin_self x)
  rw [← he] at hm
  exact G.not_mem_child_basin hr hx hc (G.mem_basinFinset.mp hm)

end PortGraph

inductive Phase (V : Type u) (b : ℕ)
  | enter (x : V)
  | scan (x : V) (j : ℕ)
  | found
  | exhausted
  deriving DecidableEq

namespace Phase

variable (G : PortGraph V b) (goal : V → Prop) [DecidablePred goal]

def step : Phase V b → Phase V b
  | enter x => if goal x then found else scan x 0
  | scan x j =>
    if h : j < b then
      match G.child x ⟨j, h⟩ with
      | some y => enter y
      | none => scan x (j + 1)
    else
      match G.up x with
      | none => exhausted
      | some (p, i) => scan p (i.val + 1)
  | found => found
  | exhausted => exhausted

theorem step_scan_port (x : V) (i : Fin b) :
    step G goal (.scan x i.val) =
      (match G.child x i with
       | some y => .enter y
       | none => .scan x (i.val + 1)) := by
  rcases i with ⟨j, hj⟩
  simp [step, hj]

theorem step_scan_end (x : V) :
    step G goal (.scan x b) =
      (match G.up x with
       | none => .exhausted
       | some (p, i) => .scan p (i.val + 1)) := by
  simp [step]

def run : ℕ → Phase V b → Phase V b
  | 0, p => p
  | n + 1, p => step G goal (run n p)

@[simp] theorem run_zero (p : Phase V b) : run G goal 0 p = p := rfl

@[simp] theorem run_succ (n : ℕ) (p : Phase V b) :
    run G goal (n + 1) p = step G goal (run G goal n p) := rfl

theorem run_add (m n : ℕ) (p : Phase V b) :
    run G goal (m + n) p = run G goal n (run G goal m p) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.add_succ, run_succ, ih]

@[simp] theorem iterate_step_found (n : ℕ) :
    run G goal n (.found : Phase V b) = .found := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, ih]; rfl

@[simp] theorem iterate_step_exhausted (n : ℕ) :
    run G goal n (.exhausted : Phase V b) = .exhausted := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ, ih]; rfl

theorem run_found_mono {p : Phase V b} {m n : ℕ} (hle : m ≤ n)
    (h : run G goal m p = .found) : run G goal n p = .found := by
  have he : n = m + (n - m) := by omega
  rw [he, run_add, h, iterate_step_found]

theorem run_exhausted_mono {p : Phase V b} {m n : ℕ} (hle : m ≤ n)
    (h : run G goal m p = .exhausted) : run G goal n p = .exhausted := by
  have he : n = m + (n - m) := by omega
  rw [he, run_add, h, iterate_step_exhausted]

def Reaches (p q : Phase V b) : Prop := ∃ n, run G goal n p = q

theorem reaches_refl (p : Phase V b) : Reaches G goal p p := ⟨0, rfl⟩

theorem reaches_step {p q : Phase V b} (h : step G goal p = q) :
    Reaches G goal p q := ⟨1, h⟩

theorem reaches_trans {p q s : Phase V b}
    (h₁ : Reaches G goal p q) (h₂ : Reaches G goal q s) :
    Reaches G goal p s := by
  rcases h₁ with ⟨m, hm⟩
  rcases h₂ with ⟨n, hn⟩
  exact ⟨m + n, by rw [run_add, hm, hn]⟩

/-- Invariant for every phase, including the port-index bound. -/
def Valid (r : V) : Phase V b → Prop
  | enter x => x ∈ G.Basin r
  | scan x j => x ∈ G.Basin r ∧ j ≤ b
  | found => True
  | exhausted => True

/-- The live part of Valid excludes the absorbing terminal phases. -/
def Live (r : V) : Phase V b → Prop
  | enter x => x ∈ G.Basin r
  | scan x j => x ∈ G.Basin r ∧ j ≤ b
  | found => False
  | exhausted => False

def Terminal (p : Phase V b) : Prop := p = .found ∨ p = .exhausted

theorem terminal_mono {p : Phase V b} {m n : ℕ} (hle : m ≤ n)
    (ht : Terminal (run G goal m p)) : Terminal (run G goal n p) := by
  rcases ht with hf | he
  · exact Or.inl (run_found_mono G goal hle hf)
  · exact Or.inr (run_exhausted_mono G goal hle he)

theorem live_of_valid {r : V} {p : Phase V b}
    (hv : Valid G r p) (hn : ¬ Terminal p) : Live G r p := by
  cases p with
  | enter x => exact hv
  | scan x j => exact hv
  | found => exact (hn (Or.inl rfl)).elim
  | exhausted => exact (hn (Or.inr rfl)).elim

theorem valid_step {r : V} (hr : G.succ r = none) {p : Phase V b}
    (hp : Valid G r p) : Valid G r (step G goal p) := by
  cases p with
  | enter x =>
    change x ∈ G.Basin r at hp
    by_cases hg : goal x <;> simp [step, hg, Valid, hp]
  | scan x j =>
    change x ∈ G.Basin r ∧ j ≤ b at hp
    by_cases hj : j < b
    · let i : Fin b := ⟨j, hj⟩
      have hs := step_scan_port G goal x i
      change step G goal (.scan x j) = _ at hs
      rw [hs]
      cases hc : G.child x i with
      | none =>
        exact ⟨hp.1, by omega⟩
      | some y =>
        exact G.basin_child hp.1 hc
    · have he : j = b := by omega
      subst j
      rw [step_scan_end]
      cases hu : G.up x with
      | none => trivial
      | some p =>
        rcases p with ⟨y, i⟩
        exact ⟨G.basin_up hr hp.1 hu, by have := i.isLt; omega⟩
  | found => trivial
  | exhausted => trivial

theorem run_valid {r : V} (hr : G.succ r = none) (n : ℕ) :
    Valid G r (run G goal n (.enter r)) := by
  induction n with
  | zero => exact G.mem_basin_self r
  | succ n ih => exact valid_step G goal hr ih

theorem run_enter_mem_basin {r x : V} (hr : G.succ r = none) {n : ℕ}
    (h : run G goal n (.enter r) = .enter x) : x ∈ G.Basin r := by
  have hv := run_valid G goal hr n
  rw [h] at hv
  exact hv

theorem run_scan_mem_basin {r x : V} (hr : G.succ r = none) {n j : ℕ}
    (h : run G goal n (.enter r) = .scan x j) :
    x ∈ G.Basin r ∧ j ≤ b := by
  have hv := run_valid G goal hr n
  rw [h] at hv
  exact hv

/-- Proof-only inverse for nonterminal transitions. -/
def pred : Phase V b → Option (Phase V b)
  | enter x => (G.up x).map (fun p => scan p.1 p.2.val)
  | scan x 0 => some (enter x)
  | scan x (j + 1) =>
    if h : j < b then
      match G.child x ⟨j, h⟩ with
      | none => some (scan x j)
      | some y => some (scan y b)
    else none
  | found => none
  | exhausted => none

theorem pred_root (r : V) (hr : G.succ r = none) :
    pred G (.enter r) = none := by
  simp [pred, G.up_none_of_blocked hr]

theorem pred_scan_next (x : V) (i : Fin b) :
    pred G (.scan x (i.val + 1)) =
      (match G.child x i with
       | none => some (.scan x i.val)
       | some y => some (.scan y b)) := by
  rcases i with ⟨j, hj⟩
  simp [pred, hj]

theorem pred_step (r : V) {p : Phase V b} (hp : Live G r p)
    (hq : Live G r (step G goal p)) :
    pred G (step G goal p) = some p := by
  cases p with
  | enter x =>
    by_cases hg : goal x
    · simp [step, hg, Live] at hq
    · simp [step, hg, pred]
  | scan x j =>
    change x ∈ G.Basin r ∧ j ≤ b at hp
    by_cases hj : j < b
    · let i : Fin b := ⟨j, hj⟩
      have hs := step_scan_port G goal x i
      change step G goal (.scan x j) = _ at hs
      rw [hs]
      cases hc : G.child x i with
      | none =>
        change pred G (.scan x (i.val + 1)) = some (.scan x i.val)
        rw [pred_scan_next, hc]
      | some y =>
        have hu := (G.port_iff x i y).mp hc
        change pred G (.enter y) = some (.scan x i.val)
        simp [pred, hu]
    · have he : j = b := by omega
      subst j
      have hs := step_scan_end G goal x
      rw [hs]
      cases hu : G.up x with
      | none =>
        rw [hs, hu] at hq
        exact hq.elim
      | some p =>
        rcases p with ⟨y, i⟩
        change pred G (.scan y (i.val + 1)) = some (.scan x b)
        rw [pred_scan_next, (G.port_iff y i x).mpr hu]
  | found => exact hp.elim
  | exhausted => exact hp.elim

/-- On a live prefix, equality of two phases implies equality of times. -/
theorem live_prefix_injective (r : V) (hr : G.succ r = none) (K : ℕ)
    (hl : ∀ n ≤ K, Live G r (run G goal n (.enter r))) :
    ∀ i j : ℕ, i ≤ K → j ≤ K →
      run G goal i (.enter r) = run G goal j (.enter r) → i = j := by
  have hp : ∀ n, n + 1 ≤ K →
      pred G (run G goal (n + 1) (.enter r)) =
        some (run G goal n (.enter r)) := by
    intro n hn
    exact pred_step G goal r (hl n (by omega)) (hl (n + 1) hn)
  intro i
  induction i with
  | zero =>
    intro j hi hj he
    cases j with
    | zero => rfl
    | succ j =>
      have h := hp j hj
      rw [← he] at h
      change pred G (.enter r) = some (run G goal j (.enter r)) at h
      rw [pred_root G r hr] at h
      cases h
  | succ i ih =>
    intro j hi hj he
    cases j with
    | zero =>
      have h := hp i hi
      rw [he] at h
      change pred G (.enter r) = some (run G goal i (.enter r)) at h
      rw [pred_root G r hr] at h
      cases h
    | succ j =>
      have h₁ := hp i hi
      have h₂ := hp j hj
      have he' := congrArg (pred G) he
      rw [h₁, h₂] at he'
      exact congrArg Nat.succ
        (ih j (by omega) (by omega) (Option.some.inj he'))

/-- A scan phase cannot report a goal directly. -/
theorem step_scan_ne_found (x : V) (j : ℕ) :
    step G goal (.scan x j) ≠ .found := by
  by_cases hj : j < b
  · simp only [step, dite_eq_left hj]
    cases G.child x ⟨j, hj⟩ <;> simp
  · simp only [step, dite_eq_right hj]
    cases G.up x with
    | none => simp
    | some p =>
      rcases p with ⟨y, i⟩
      simp

theorem run_found_sound {r : V} (hr : G.succ r = none) (n : ℕ)
    (h : run G goal n (.enter r) = .found) :
    ∃ x ∈ G.Basin r, goal x := by
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [run_succ] at h
    cases hp : run G goal n (.enter r) with
    | enter x =>
      have hx := run_enter_mem_basin G goal hr hp
      by_cases hg : goal x
      · exact ⟨x, hx, hg⟩
      · rw [hp] at h
        simp [step, hg] at h
    | scan x j =>
      rw [hp] at h
      exact (step_scan_ne_found G goal x j h).elim
    | found => exact ih hp
    | exhausted =>
      rw [hp] at h
      cases h

/- Completeness proof: a subtree either reports a goal or reaches
   its final scan phase, having ruled out all goals in that subtree. -/

def Visit (x : V) : Prop :=
  Reaches G goal (.enter x) .found ∨
    (Reaches G goal (.enter x) (.scan x b) ∧
      ∀ z ∈ G.Basin x, ¬ goal z)

private theorem scan_one (x : V) (i : Fin b)
    (hchild : ∀ y, G.child x i = some y → Visit G goal y) :
    Reaches G goal (.scan x i.val) .found ∨
      (Reaches G goal (.scan x i.val) (.scan x (i.val + 1)) ∧
        ∀ y, G.child x i = some y → ∀ z ∈ G.Basin y, ¬ goal z) := by
  cases hc : G.child x i with
  | none =>
    right
    refine ⟨reaches_step G goal ?_, ?_⟩
    · rw [step_scan_port, hc]
    · intro y hy
      cases hy
  | some y =>
    have hdown : Reaches G goal (.scan x i.val) (.enter y) :=
      reaches_step G goal (by rw [step_scan_port, hc])
    rcases hchild y hc with hf | ⟨hd, hno⟩
    · exact Or.inl (reaches_trans G goal hdown hf)
    · have hback : Reaches G goal (.scan y b) (.scan x (i.val + 1)) :=
        reaches_step G goal (by
          rw [step_scan_end, (G.port_iff x i y).mp hc])
      right
      refine ⟨reaches_trans G goal (reaches_trans G goal hdown hd) hback, ?_⟩
      intro y' hy' z hz
      have he : y = y' := Option.some.inj hy'
      subst y'
      exact hno z hz

private theorem scan_suffix (x : V)
    (hchild : ∀ (i : Fin b) (y : V), G.child x i = some y → Visit G goal y) :
    ∀ (l j : ℕ), j + l = b →
      Reaches G goal (.scan x j) .found ∨
        (Reaches G goal (.scan x j) (.scan x b) ∧
          ∀ (i : Fin b), j ≤ i.val →
            ∀ y, G.child x i = some y → ∀ z ∈ G.Basin y, ¬ goal z) := by
  intro l
  induction l with
  | zero =>
    intro j hj
    have he : j = b := by omega
    subst j
    right
    refine ⟨reaches_refl G goal _, ?_⟩
    intro i hi
    have := i.isLt
    omega
  | succ l ih =>
    intro j hj
    have hjlt : j < b := by omega
    let i : Fin b := ⟨j, hjlt⟩
    have hfirst := scan_one G goal x i (hchild i)
    change Reaches G goal (.scan x j) .found ∨
      (Reaches G goal (.scan x j) (.scan x (j + 1)) ∧
        ∀ y, G.child x i = some y → ∀ z ∈ G.Basin y, ¬ goal z) at hfirst
    rcases hfirst with hf | ⟨hnext, hno⟩
    · exact Or.inl hf
    · rcases ih (j + 1) (by omega) with hf | ⟨hdone, htail⟩
      · exact Or.inl (reaches_trans G goal hnext hf)
      · right
        refine ⟨reaches_trans G goal hnext hdone, ?_⟩
        intro i' hi' y hy z hz
        by_cases he : i'.val = j
        · have hei : i' = i := Fin.ext he
          subst i'
          exact hno y hy z hz
        · exact htail i' (by omega) y hy z hz

variable [Fintype V]

theorem visit_of_basin {r : V} (hr : G.succ r = none) :
    ∀ x ∈ G.Basin r, Visit G goal x := by
  have aux : ∀ n : ℕ, ∀ x : V, (G.basinFinset x).card = n →
      x ∈ G.Basin r → Visit G goal x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hn hx
      by_cases hg : goal x
      · exact Or.inl (reaches_step G goal (by simp [step, hg]))
      · have hchildren : ∀ (i : Fin b) (y : V),
            G.child x i = some y → Visit G goal y := by
          intro i y hc
          have hl := G.child_card_lt hr hx hc
          exact ih (G.basinFinset y).card (by omega) y rfl (G.basin_child hx hc)
        have hstart : Reaches G goal (.enter x) (.scan x 0) :=
          reaches_step G goal (by simp [step, hg])
        rcases scan_suffix G goal x hchildren b 0 (by omega) with
          hf | ⟨hd, hno⟩
        · exact Or.inl (reaches_trans G goal hstart hf)
        · right
          refine ⟨reaches_trans G goal hstart hd, ?_⟩
          intro z hz
          rcases G.basin_cases hz with he | ⟨i, y, hc, hz'⟩
          · subst z
            exact hg
          · exact hno i (Nat.zero_le _) y hc z hz'
  intro x hx
  exact aux (G.basinFinset x).card x rfl hx

/- Exact cardinal bound: each vertex contributes one enter and b+1 scans. -/

private noncomputable def liveKey (r : V) :
    (p : Phase V b) → Live G r p →
      {x : V // x ∈ G.basinFinset r} × Fin (b + 2)
  | enter x, h => ⟨⟨x, G.mem_basinFinset.mpr h⟩, ⟨0, by omega⟩⟩
  | scan x j, h =>
    ⟨⟨x, G.mem_basinFinset.mpr h.1⟩, ⟨j + 1, by have := h.2; omega⟩⟩
  | found, h => False.elim h
  | exhausted, h => False.elim h

private theorem liveKey_inj (r : V) {p q : Phase V b}
    (hp : Live G r p) (hq : Live G r q)
    (he : liveKey G r p hp = liveKey G r q hq) : p = q := by
  cases p with
  | enter x =>
    cases q with
    | enter y =>
      have hxy : x = y := congrArg (fun a => a.1.val) he
      subst y
      rfl
    | scan y j =>
      have hj : 0 = j + 1 := congrArg (fun a => a.2.val) he
      omega
    | found => exact hq.elim
    | exhausted => exact hq.elim
  | scan x j =>
    cases q with
    | enter y =>
      have hj : j + 1 = 0 := congrArg (fun a => a.2.val) he
      omega
    | scan y k =>
      have hxy : x = y := congrArg (fun a => a.1.val) he
      have hjk : j + 1 = k + 1 := congrArg (fun a => a.2.val) he
      have hj : j = k := by omega
      subst y
      subst k
      rfl
    | found => exact hq.elim
    | exhausted => exact hq.elim
  | found => exact hp.elim
  | exhausted => exact hp.elim

/-- Sharp uniform bound; the terminal phase is absorbing. -/
theorem dfs_total_basin (r : V) (hr : G.succ r = none) :
    Terminal (run G goal ((b + 2) * (G.basinFinset r).card) (.enter r)) := by
  classical
  let K := (b + 2) * (G.basinFinset r).card
  change Terminal (run G goal K (.enter r))
  by_contra h
  have hl : ∀ n ≤ K, Live G r (run G goal n (.enter r)) := by
    intro n hn
    apply live_of_valid G (run_valid G goal hr n)
    intro ht
    exact h (terminal_mono G goal hn ht)
  let f : Fin (K + 1) → {x : V // x ∈ G.basinFinset r} × Fin (b + 2) :=
    fun i => liveKey G r (run G goal i.val (.enter r))
      (hl i.val (by have := i.isLt; omega))
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    apply live_prefix_injective G goal r hr K hl i.val j.val
    · have := i.isLt
      omega
    · have := j.isLt
      omega
    · exact liveKey_inj G r _ _ he
  have hc := Fintype.card_le_of_injective f hinj
  have hc' : K + 1 ≤ (G.basinFinset r).card * (b + 2) := by
    simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] using hc
  have hc'' : K + 1 ≤ K := by simpa [K, Nat.mul_comm] using hc'
  omega

/-- Original requested bound with the full finite vertex type. -/
theorem dfs_total (r : V) (hr : G.succ r = none) :
    run G goal ((b + 2) * Fintype.card V) (.enter r) = .found ∨
    run G goal ((b + 2) * Fintype.card V) (.enter r) = .exhausted := by
  exact terminal_mono G goal
    (Nat.mul_le_mul_left (b + 2) (G.basin_card_le r))
    (dfs_total_basin G goal r hr)

/-- Found at some time iff the basin contains a goal. -/
theorem dfs_found_iff_exists (r : V) (hr : G.succ r = none) :
    Reaches G goal (.enter r) .found ↔ ∃ x ∈ G.Basin r, goal x := by
  constructor
  · rintro ⟨n, hn⟩
    exact run_found_sound G goal hr n hn
  · rintro ⟨x, hx, hg⟩
    rcases visit_of_basin G goal hr r (G.mem_basin_self r) with hf | ⟨_, hno⟩
    · exact hf
    · exact (hno x hx hg).elim

/-- Once a run is terminal, any eventual goal must already have been found. -/
theorem terminal_found_iff {r : V} (hr : G.succ r = none) {n : ℕ}
    (ht : Terminal (run G goal n (.enter r))) :
    run G goal n (.enter r) = .found ↔ ∃ x ∈ G.Basin r, goal x := by
  constructor
  · exact run_found_sound G goal hr n
  · intro hg
    obtain ⟨m, hm⟩ := (dfs_found_iff_exists G goal r hr).mpr hg
    rcases ht with hf | he
    · exact hf
    · rcases le_total m n with hmn | hnm
      · exact run_found_mono G goal hmn hm
      · have he' := run_exhausted_mono G goal hnm he
        rw [hm] at he'
        cases he'

theorem dfs_found_iff_basin (r : V) (hr : G.succ r = none) :
    run G goal ((b + 2) * (G.basinFinset r).card) (.enter r) = .found ↔
      ∃ x ∈ G.Basin r, goal x :=
  terminal_found_iff G goal hr (dfs_total_basin G goal r hr)

theorem dfs_found_iff (r : V) (hr : G.succ r = none) :
    run G goal ((b + 2) * Fintype.card V) (.enter r) = .found ↔
      ∃ x ∈ G.Basin r, goal x :=
  terminal_found_iff G goal hr (dfs_total G goal r hr)

theorem dfs_exhausted_iff (r : V) (hr : G.succ r = none) :
    run G goal ((b + 2) * Fintype.card V) (.enter r) = .exhausted ↔
      ∀ x ∈ G.Basin r, ¬ goal x := by
  constructor
  · intro he x hx hg
    have hf := (dfs_found_iff G goal r hr).mpr ⟨x, hx, hg⟩
    rw [he] at hf
    cases hf
  · intro hno
    rcases dfs_total G goal r hr with hf | he
    · obtain ⟨x, hx, hg⟩ := (dfs_found_iff G goal r hr).mp hf
      exact (hno x hx hg).elim
    · exact he

/-- Time bound and the invariant at every time, not just up to termination. -/
theorem dfs_total_with_invariant (r : V) (hr : G.succ r = none) :
    (∃ n ≤ (b + 2) * (G.basinFinset r).card,
      Terminal (run G goal n (.enter r))) ∧
      ∀ n, Valid G r (run G goal n (.enter r)) :=
  ⟨⟨_, le_rfl, dfs_total_basin G goal r hr⟩, run_valid G goal hr⟩

end Phase
end PortDFS
