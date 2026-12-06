module
public import Mathlib.Data.Fin.Basic
public import Lean.Elab.Tactic.Omega
@[expose] public section

/-!
# Inductive counting in finite directed graphs

Immerman, *Nondeterministic Space is Closed Under Complementation*.
A scan visits each vertex in order and may mark it only after a bounded
path witness. Matching the known number of reachable vertices certifies
that no reachable vertex was skipped. This permits counting the next
reachability layer and testing nonreachability at the full horizon.
-/

namespace Agafonov.Closing.Holzer2

open scoped Classical

/-- Bounded paths allow stationary steps, so the counter is an upper
bound on the number of graph edges traversed. -/
inductive CountReach {n : ℕ} (edge : Fin n → Fin n → Bool) (start : Fin n) :
    ℕ → Fin n → Prop
  | zero : CountReach edge start 0 start
  | step {t a b} : CountReach edge start t a → (a = b ∨ edge a b = true) →
      CountReach edge start (t + 1) b

/-- A bounded path survives an increase of its counter. -/
theorem countReach_mono {n : ℕ} {edge : Fin n → Fin n → Bool} {s v : Fin n} {t u : ℕ}
    (hle : t ≤ u) (h : CountReach edge s t v) : CountReach edge s u v := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  have hp (d : ℕ) : CountReach edge s (t + d) v := by
    induction d with
    | zero => exact h
    | succ d ih => exact .step ih (.inl rfl)
  rw [hm]
  exact hp m

/-- One extra step searches the preceding layer for the target or a predecessor. -/
theorem countReach_succ_iff {n : ℕ} {edge : Fin n → Fin n → Bool} {s v : Fin n} {t : ℕ} :
    CountReach edge s (t + 1) v ↔
      ∃ a, CountReach edge s t a ∧ (a = v ∨ edge a v = true) := by
  constructor
  · intro h
    cases h with
    | step hp he => exact ⟨_, hp, he⟩
  · rintro ⟨a, hp, he⟩
    exact .step hp he

/-- A specification count of vertices with index below the prefix length. -/
noncomputable def vertexPrefixCount {n : ℕ} (P : Fin n → Prop) : ℕ → ℕ
  | 0 => 0
  | i + 1 => vertexPrefixCount P i +
      if h : i < n then (if P ⟨i, h⟩ then 1 else 0) else 0

private theorem vertexPrefixCount_succ {n i : ℕ} (P : Fin n → Prop) (hi : i < n) :
    vertexPrefixCount P (i + 1) = vertexPrefixCount P i + (if P ⟨i, hi⟩ then 1 else 0) := by
  rw [vertexPrefixCount, dite_eq_left hi]

/-- The specification count of the entire bounded reachability layer. -/
noncomputable def reachableCount {n : ℕ} (edge : Fin n → Fin n → Bool) (start : Fin n)
    (t : ℕ) : ℕ :=
  vertexPrefixCount (CountReach edge start t) n

/-- One streaming pass. The three state components are the next vertex
index, the number marked so far, and whether a marked vertex satisfied
the query. Only a bounded path permits a mark. -/
inductive ReachMarkScan {n : ℕ} (edge : Fin n → Fin n → Bool) (start : Fin n)
    (t : ℕ) (query : Fin n → Bool) : ℕ → ℕ → Bool → Prop
  | start : ReachMarkScan edge start t query 0 0 false
  | skip {i marked hit} (hi : i < n) :
      ReachMarkScan edge start t query i marked hit →
      ReachMarkScan edge start t query (i + 1) marked hit
  | mark {i marked hit} (hi : i < n) :
      ReachMarkScan edge start t query i marked hit →
      CountReach edge start t ⟨i, hi⟩ →
      ReachMarkScan edge start t query (i + 1) (marked + 1) (hit || query ⟨i, hi⟩)

private def prefixHit {n : ℕ} (P : Fin n → Prop) (query : Fin n → Bool) (i : ℕ) : Prop :=
  ∃ v : Fin n, v.val < i ∧ P v ∧ query v = true

private theorem prefixHit_succ {n i : ℕ} (P : Fin n → Prop) (query : Fin n → Bool)
    (hi : i < n) :
    prefixHit P query (i + 1) ↔
      prefixHit P query i ∨ (P ⟨i, hi⟩ ∧ query ⟨i, hi⟩ = true) := by
  constructor
  · rintro ⟨v, hv, hP, hquery⟩
    by_cases hlt : v.val < i
    · exact .inl ⟨v, hlt, hP, hquery⟩
    · have he : v = ⟨i, hi⟩ := Fin.ext (by
        change v.val = i
        omega)
      subst v
      exact .inr ⟨hP, hquery⟩
  · rintro (⟨v, hv, hP, hquery⟩ | ⟨hP, hquery⟩)
    · exact ⟨v, by omega, hP, hquery⟩
    · exact ⟨⟨i, hi⟩, Nat.lt_succ_self i, hP, hquery⟩

/-- A scan never overcounts. At the exact count its hit bit is correct. -/
theorem reachMarkScan_sound {n : ℕ} {edge : Fin n → Fin n → Bool} {s : Fin n}
    {t i marked : ℕ} {query : Fin n → Bool} {hit : Bool}
    (h : ReachMarkScan edge s t query i marked hit) :
    marked ≤ vertexPrefixCount (CountReach edge s t) i ∧
      (hit = true → ∃ v : Fin n, v.val < i ∧ CountReach edge s t v ∧ query v = true) ∧
      (marked = vertexPrefixCount (CountReach edge s t) i →
        (hit = true ↔ ∃ v : Fin n, v.val < i ∧ CountReach edge s t v ∧ query v = true)) := by
  change marked ≤ vertexPrefixCount (CountReach edge s t) i ∧
    (hit = true → prefixHit (CountReach edge s t) query i) ∧
    (marked = vertexPrefixCount (CountReach edge s t) i →
      (hit = true ↔ prefixHit (CountReach edge s t) query i))
  induction h with
  | start =>
    refine ⟨(Nat.le_refl _), (fun he => (Bool.false_ne_true he).elim), fun _ => ?_⟩
    constructor
    · intro he
      cases he
    · rintro ⟨v, hv, _, _⟩
      omega
  | @skip i marked hit hi _ ih =>
    obtain ⟨hle, hforward, hexact⟩ := ih
    rw [vertexPrefixCount_succ _ hi, prefixHit_succ _ _ hi]
    refine ⟨by omega, fun he => .inl (hforward he), fun he => ?_⟩
    have hmiss : ¬ CountReach edge s t ⟨i, hi⟩ := by
      intro hr
      rw [ite_eq_left hr] at he
      omega
    rw [ite_eq_right hmiss, Nat.add_zero] at he
    exact (hexact he).trans ⟨Or.inl, fun h => h.elim id (fun hh => (hmiss hh.1).elim)⟩
  | @mark i marked hit hi _ hw ih =>
    obtain ⟨hle, hforward, hexact⟩ := ih
    rw [vertexPrefixCount_succ _ hi, ite_eq_left hw, prefixHit_succ _ _ hi, Bool.or_eq_true_iff]
    refine ⟨by omega, ?_, fun he => ?_⟩
    · rintro (hh | hq)
      · exact .inl (hforward hh)
      · exact .inr ⟨hw, hq⟩
    · have hm : marked = vertexPrefixCount (CountReach edge s t) i := by omega
      constructor
      · rintro (hh | hq)
        · exact .inl ((hexact hm).mp hh)
        · exact .inr ⟨hw, hq⟩
      · rintro (hh | ⟨_, hq⟩)
        · exact .inl ((hexact hm).mpr hh)
        · exact .inr hq

/-- A scan can achieve the exact count by marking each bounded reachable
vertex with one path witness as it is visited. -/
theorem reachMarkScan_complete {n : ℕ} (edge : Fin n → Fin n → Bool) (s : Fin n)
    (t : ℕ) (query : Fin n → Bool) (i : ℕ) (hi : i ≤ n) :
    ∃ hit, ReachMarkScan edge s t query i (vertexPrefixCount (CountReach edge s t) i) hit := by
  induction i with
  | zero => exact ⟨false, .start⟩
  | succ i ih =>
    have hlt : i < n := by omega
    obtain ⟨hit, hs⟩ := ih (by omega)
    rw [vertexPrefixCount_succ _ hlt]
    by_cases h : CountReach edge s t ⟨i, hlt⟩
    · rw [ite_eq_left h]
      exact ⟨_, .mark hlt hs h⟩
    · rw [ite_eq_right h, Nat.add_zero]
      exact ⟨_, .skip hlt hs⟩

/-- The predecessor query used to classify a vertex in the next layer. -/
def reachQuery {n : ℕ} (edge : Fin n → Fin n → Bool) (target v : Fin n) : Bool :=
  decide (v = target) || edge v target

/-- Classify one vertex in the next layer using the previous count.
A successful pass must match that count exactly. -/
def ReachClassify {n : ℕ} (edge : Fin n → Fin n → Bool) (s : Fin n)
    (t previous : ℕ) (target : Fin n) (hit : Bool) : Prop :=
  ReachMarkScan edge s t (reachQuery edge target) n previous hit

private theorem reachQuery_iff {n : ℕ} (edge : Fin n → Fin n → Bool) (v target : Fin n) :
    reachQuery edge target v = true ↔ v = target ∨ edge v target = true := by
  rw [reachQuery, Bool.or_eq_true_iff, decide_eq_true_iff]

/-- With the correct preceding count, a witness for classification exists
exactly for the correct next-layer bit. -/
theorem reachClassify_iff {n : ℕ} (edge : Fin n → Fin n → Bool) (s : Fin n)
    (t previous : ℕ) (hprevious : previous = reachableCount edge s t)
    (target : Fin n) (hit : Bool) :
    ReachClassify edge s t previous target hit ↔
      (hit = true ↔ CountReach edge s (t + 1) target) := by
  have hquery : (∃ v : Fin n, v.val < n ∧ CountReach edge s t v ∧
      reachQuery edge target v = true) ↔ CountReach edge s (t + 1) target := by
    rw [countReach_succ_iff]
    constructor
    · rintro ⟨v, _, hv, hq⟩
      exact ⟨v, hv, (reachQuery_iff edge v target).mp hq⟩
    · rintro ⟨v, hv, hq⟩
      exact ⟨v, v.isLt, hv, (reachQuery_iff edge v target).mpr hq⟩
  have hexact (b : Bool) (h : ReachClassify edge s t previous target b) :
      b = true ↔ CountReach edge s (t + 1) target :=
    ((reachMarkScan_sound h).2.2 hprevious).trans hquery
  constructor
  · exact hexact hit
  · intro h
    obtain ⟨b, hb⟩ := reachMarkScan_complete edge s t (reachQuery edge target) n (Nat.le_refl _)
    have hclass : ReachClassify edge s t previous target b := by
      rw [ReachClassify, hprevious]
      exact hb
    have he : hit = b := Bool.eq_iff_iff.mpr (h.trans (hexact b hclass).symm)
    exact he.symm ▸ hclass

/-- The false branch is a certificate of nonreachability in the next layer. -/
theorem reachClassify_false_iff {n : ℕ} (edge : Fin n → Fin n → Bool) (s : Fin n)
    (t previous : ℕ) (hprevious : previous = reachableCount edge s t) (target : Fin n) :
    ReachClassify edge s t previous target false ↔ ¬ CountReach edge s (t + 1) target := by
  rw [reachClassify_iff edge s t previous hprevious target false]
  exact ⟨fun h hr => Bool.false_ne_true (h.mpr hr),
    fun hn => ⟨fun h => (Bool.false_ne_true h).elim, fun hr => (hn hr).elim⟩⟩

/-- Scan target vertices in order and add their certified classification bits.
The state is the next target index and one accumulator. The inner scan
for one target reuses its counters at each iteration. -/
inductive ReachNextCount {n : ℕ} (edge : Fin n → Fin n → Bool) (s : Fin n)
    (t previous : ℕ) : ℕ → ℕ → Prop
  | start : ReachNextCount edge s t previous 0 0
  | advance {i acc} (hi : i < n) (hit : Bool) :
      ReachNextCount edge s t previous i acc →
      ReachClassify edge s t previous ⟨i, hi⟩ hit →
      ReachNextCount edge s t previous (i + 1) (acc + hit.toNat)

/-- Every successful next-layer count is exact at its scanned prefix. -/
theorem reachNextCount_sound {n : ℕ} {edge : Fin n → Fin n → Bool} {s : Fin n}
    {t previous i acc : ℕ} (hprevious : previous = reachableCount edge s t)
    (h : ReachNextCount edge s t previous i acc) :
    acc = vertexPrefixCount (CountReach edge s (t + 1)) i := by
  induction h with
  | start => rfl
  | @advance i acc hi hit _ hclass ih =>
    have hbit := (reachClassify_iff edge s t previous hprevious ⟨i, hi⟩ hit).mp hclass
    rw [vertexPrefixCount_succ _ hi, ih]
    cases hit with
    | false =>
      have hn : ¬ CountReach edge s (t + 1) ⟨i, hi⟩ := fun hr => Bool.false_ne_true (hbit.mpr hr)
      simp only [ite_eq_right hn, Bool.toNat_false]
    | true =>
      simp only [ite_eq_left (hbit.mp rfl), Bool.toNat_true]

/-- Each prefix of the next-layer count admits a successful scan. -/
theorem reachNextCount_complete {n : ℕ} (edge : Fin n → Fin n → Bool) (s : Fin n)
    (t previous : ℕ) (hprevious : previous = reachableCount edge s t) (i : ℕ) (hi : i ≤ n) :
    ReachNextCount edge s t previous i (vertexPrefixCount (CountReach edge s (t + 1)) i) := by
  induction i with
  | zero => exact .start
  | succ i ih =>
    have hlt : i < n := by omega
    let hit := decide (CountReach edge s (t + 1) ⟨i, hlt⟩)
    have hbit : hit = true ↔ CountReach edge s (t + 1) ⟨i, hlt⟩ := decide_eq_true_iff
    have hclass := (reachClassify_iff edge s t previous hprevious ⟨i, hlt⟩ hit).mpr hbit
    have hs := ReachNextCount.advance hlt hit (ih (by omega)) hclass
    rw [vertexPrefixCount_succ _ hlt]
    by_cases h : CountReach edge s (t + 1) ⟨i, hlt⟩
    · rw [ite_eq_left h]
      rw [hbit.mpr h] at hs
      exact hs
    · rw [ite_eq_right h]
      have hf : hit = false := Bool.eq_iff_iff.mpr ⟨fun ht => (h (hbit.mp ht)).elim,
        fun hf => (Bool.false_ne_true hf).elim⟩
      rw [hf] at hs
      exact hs

private theorem countReach_zero_iff {n : ℕ} {edge : Fin n → Fin n → Bool} {s v : Fin n} :
    CountReach edge s 0 v ↔ v = s := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .zero

/-- The initial reachability layer contains only its source vertex. -/
theorem reachableCount_zero {n : ℕ} (edge : Fin n → Fin n → Bool) (s : Fin n) :
    reachableCount edge s 0 = 1 := by
  have hp (i : ℕ) (hi : i ≤ n) :
      vertexPrefixCount (CountReach edge s 0) i = if s.val < i then 1 else 0 := by
    induction i with
    | zero => simp only [vertexPrefixCount, Nat.not_lt_zero, ite_false]
    | succ i ih =>
      have hlt : i < n := by omega
      rw [vertexPrefixCount_succ _ hlt, ih (by omega), countReach_zero_iff]
      by_cases he : i = s.val
      · have hfin : (⟨i, hlt⟩ : Fin n) = s := Fin.ext he
        rw [ite_eq_left hfin, ite_eq_right (show ¬ s.val < i by omega), ite_eq_left (show s.val < i + 1 by omega)]
      · have hfin : (⟨i, hlt⟩ : Fin n) ≠ s := fun hm => he (congrArg Fin.val hm)
        have heq : (s.val < i + 1) = (s.val < i) := propext (by omega)
        simp only [ite_eq_right hfin, Nat.add_zero, heq]
  unfold reachableCount
  rw [hp n (Nat.le_refl _), ite_eq_left s.isLt]

/-- The outer loop starts with the singleton source layer and carries
only the step index and the latest count. -/
inductive ReachCountRun {n : ℕ} (edge : Fin n → Fin n → Bool) (s : Fin n) : ℕ → ℕ → Prop
  | start : ReachCountRun edge s 0 1
  | advance {t previous next} :
      ReachCountRun edge s t previous → ReachNextCount edge s t previous n next →
      ReachCountRun edge s (t + 1) next

/-- The successful count at every outer-loop iteration is unique and exact. -/
theorem reachCountRun_iff {n : ℕ} (edge : Fin n → Fin n → Bool) (s : Fin n) (t acc : ℕ) :
    ReachCountRun edge s t acc ↔ acc = reachableCount edge s t := by
  constructor
  · intro h
    induction h with
    | start => exact (reachableCount_zero edge s).symm
    | advance _ hs ih => exact reachNextCount_sound ih hs
  · rintro rfl
    induction t with
    | zero =>
      rw [reachableCount_zero]
      exact .start
    | succ t ih => exact .advance ih (reachNextCount_complete edge s t _ rfl n (Nat.le_refl _))

private theorem vertexPrefixCount_le {n : ℕ} (P : Fin n → Prop) (i : ℕ) :
    vertexPrefixCount P i ≤ i := by
  induction i with
  | zero => exact (Nat.le_refl _)
  | succ i ih =>
    by_cases hi : i < n
    · rw [vertexPrefixCount_succ P hi]
      split <;> omega
    · rw [vertexPrefixCount, dite_eq_right hi, Nat.add_zero]
      omega

private theorem vertexPrefixCount_subset {n : ℕ} (P Q : Fin n → Prop)
    (hsub : ∀ v, P v → Q v) (i : ℕ) :
    vertexPrefixCount P i ≤ vertexPrefixCount Q i ∧
      (vertexPrefixCount P i = vertexPrefixCount Q i → ∀ v, v.val < i → Q v → P v) := by
  induction i with
  | zero => exact ⟨(Nat.le_refl _), fun _ v hv _ => (Nat.not_lt_zero v.val hv).elim⟩
  | succ i ih =>
    obtain ⟨hle, heq⟩ := ih
    by_cases hi : i < n
    · rw [vertexPrefixCount_succ P hi, vertexPrefixCount_succ Q hi]
      have hlast (v : Fin n) (hv : v.val < i + 1) : v.val < i ∨ v = ⟨i, hi⟩ := by
        by_cases hlt : v.val < i
        · exact .inl hlt
        · exact .inr (Fin.ext (by
            change v.val = i
            omega))
      by_cases hp : P ⟨i, hi⟩
      · rw [ite_eq_left hp, ite_eq_left (hsub _ hp)]
        refine ⟨by omega, fun h v hv hq => ?_⟩
        rcases hlast v hv with hlt | rfl
        · exact heq (by omega) v hlt hq
        · exact hp
      · rw [ite_eq_right hp]
        by_cases hq : Q ⟨i, hi⟩
        · rw [ite_eq_left hq]
          exact ⟨by omega, fun h => (by omega : False).elim⟩
        · simp only [ite_eq_right hq, Nat.add_zero]
          refine ⟨hle, fun h v hv hvq => ?_⟩
          rcases hlast v hv with hlt | rfl
          · exact heq h v hlt hvq
          · exact (hq hvq).elim
    · have hp' : vertexPrefixCount P (i + 1) = vertexPrefixCount P i := by
        rw [vertexPrefixCount, dite_eq_right hi, Nat.add_zero]
      have hq' : vertexPrefixCount Q (i + 1) = vertexPrefixCount Q i := by
        rw [vertexPrefixCount, dite_eq_right hi, Nat.add_zero]
      rw [hp', hq']
      exact ⟨hle, fun h v _ hvq => heq h v (by have := v.isLt; omega) hvq⟩

/-- The mark counter stays below the scan index and the scan index never
exceeds the number of vertices. -/
theorem reachMarkScan_bounds {n : ℕ} {edge : Fin n → Fin n → Bool} {s : Fin n}
    {t i marked : ℕ} {query : Fin n → Bool} {hit : Bool}
    (h : ReachMarkScan edge s t query i marked hit) : i ≤ n ∧ marked ≤ i := by
  refine ⟨?_, Nat.le_trans (reachMarkScan_sound h).1 (vertexPrefixCount_le _ i)⟩
  cases h with
  | start => exact Nat.zero_le _
  | skip hi _ => exact Nat.succ_le_of_lt hi
  | mark hi _ _ => exact Nat.succ_le_of_lt hi

/-- For a correct previous count, the next-layer accumulator stays below
its scan index. -/
theorem reachNextCount_bounds {n : ℕ} {edge : Fin n → Fin n → Bool} {s : Fin n}
    {t previous i acc : ℕ} (hprevious : previous = reachableCount edge s t)
    (h : ReachNextCount edge s t previous i acc) : i ≤ n ∧ acc ≤ i := by
  refine ⟨?_, (by rw [reachNextCount_sound hprevious h]; exact vertexPrefixCount_le _ i)⟩
  cases h with
  | start => exact Nat.zero_le _
  | advance hi _ _ _ => exact Nat.succ_le_of_lt hi

/-- On `n` vertices the layer at step `n` already contains every vertex
witnessed by a bounded path of any length. -/
theorem countReach_horizon_iff {n : ℕ} (edge : Fin n → Fin n → Bool) (s v : Fin n) :
    CountReach edge s n v ↔ ∃ t, CountReach edge s t v := by
  have hsub (t : ℕ) (a : Fin n) (h : CountReach edge s t a) :
      CountReach edge s (t + 1) a := .step h (.inl rfl)
  have hcount (t : ℕ) := vertexPrefixCount_subset (CountReach edge s t)
    (CountReach edge s (t + 1)) (hsub t) n
  have hflat : ∃ t, t < n ∧ reachableCount edge s t = reachableCount edge s (t + 1) := by
    by_contra h
    have hgrow (m : ℕ) (hm : m ≤ n) : m + 1 ≤ reachableCount edge s m := by
      induction m with
      | zero => rw [reachableCount_zero edge s]; exact Nat.le_refl _
      | succ m ih =>
        have hle := ih (by omega)
        have hmono : reachableCount edge s m ≤ reachableCount edge s (m + 1) := (hcount m).1
        have hne : reachableCount edge s m ≠ reachableCount edge s (m + 1) :=
          fun he => h ⟨m, by omega, he⟩
        omega
    have hlo := hgrow n (Nat.le_refl _)
    have hhi : reachableCount edge s n ≤ n := vertexPrefixCount_le _ n
    omega
  obtain ⟨t, ht, hflat⟩ := hflat
  have he (a : Fin n) : CountReach edge s (t + 1) a ↔ CountReach edge s t a :=
    ⟨(hcount t).2 hflat a a.isLt, hsub t a⟩
  have hstable (m : ℕ) (a : Fin n) : CountReach edge s (t + m) a ↔ CountReach edge s t a := by
    induction m generalizing a with
    | zero => rfl
    | succ m ih =>
      change CountReach edge s ((t + m) + 1) a ↔ CountReach edge s t a
      rw [countReach_succ_iff]
      constructor
      · rintro ⟨b, hb, hEdge⟩
        exact (he a).mp (.step ((ih b).mp hb) hEdge)
      · intro ha
        exact ⟨a, (ih a).mpr ha, .inl rfl⟩
  constructor
  · intro h
    exact ⟨n, h⟩
  · rintro ⟨m, hm⟩
    by_cases hmn : m ≤ n
    · exact countReach_mono hmn hm
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show t ≤ m by omega)
      rw [hd] at hm
      exact countReach_mono (Nat.le_of_lt ht) ((hstable d v).mp hm)

/-- The complete induction and one final scan decide whether no
reachable vertex satisfies a given Boolean target predicate. -/
theorem reachCountReject_iff {n : ℕ} (edge : Fin n → Fin n → Bool) (s : Fin n)
    (query : Fin n → Bool) :
    (∃ acc, ReachCountRun edge s n acc ∧ ReachMarkScan edge s n query n acc false) ↔
      ¬ ∃ v t, CountReach edge s t v ∧ query v = true := by
  have hall : (∃ v : Fin n, v.val < n ∧ CountReach edge s n v ∧ query v = true) ↔
      ∃ v t, CountReach edge s t v ∧ query v = true := by
    constructor
    · rintro ⟨v, _, h, hq⟩
      exact ⟨v, n, h, hq⟩
    · rintro ⟨v, t, h, hq⟩
      exact ⟨v, v.isLt, (countReach_horizon_iff edge s v).mpr ⟨t, h⟩, hq⟩
  constructor
  · rintro ⟨acc, ha, hs⟩ h
    have hac := (reachCountRun_iff edge s n acc).mp ha
    exact Bool.false_ne_true (((reachMarkScan_sound hs).2.2 hac).mpr (hall.mpr h))
  · intro h
    let acc := reachableCount edge s n
    have hrun := (reachCountRun_iff edge s n acc).mpr rfl
    obtain ⟨b, hb⟩ := reachMarkScan_complete edge s n query n (Nat.le_refl _)
    cases b with
    | false => exact ⟨acc, hrun, hb⟩
    | true => exact (h (hall.mp ((reachMarkScan_sound hb).2.1 rfl))).elim


end Agafonov.Closing.Holzer2
