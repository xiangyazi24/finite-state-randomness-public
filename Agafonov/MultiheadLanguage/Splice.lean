import Agafonov.MultiheadLanguage.Pattern

/-!
# Local replay and splicing of multi-head runs

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
Theorem 1, Section 2 (P8). The transition at the end of a segment
belongs to that segment, because the letters are read at its source
configuration (audit E20).

A segment certificate records reachability under agreement on the
types at its first configuration. Certificates are indexed by the
untimed pattern, so two runs need not have equal lengths, and their
terminal configurations need not coincide.
-/

namespace Agafonov.MultiheadLanguage

variable {α : Type} {k q : ℕ}

/-- Replay of one step: equal length and equal letters under all heads. -/
theorem step_congr (sense : Bool) (A : Machine α k q) {w w' : List α}
    (hlen : w.length = w'.length) (c d : Config k q)
    (hobs : ∀ i, w[c.pos i]? = w'[c.pos i]?) (hst : Step sense A w c d) :
    Step sense A w' c d := by
  have hv : observe sense w c = observe sense w' c := by
    have hl : (fun i : Fin k => w[c.pos i]?) = (fun i : Fin k => w'[c.pos i]?) :=
      funext hobs
    unfold observe
    rw [hl]
  unfold Step at hst ⊢
  rw [hv, hlen] at hst
  exact hst

private theorem splice_run_singleton (sense : Bool) (A : Machine α k q)
    (w : List α) (c : Config k q) : IsRun sense A w [c] := by
  intro i hi
  change i + 1 < 1 at hi
  omega

/-- A nontrivial run consists of its first transition and the remaining run. -/
private theorem splice_run_cons (sense : Bool) (A : Machine α k q)
    (w : List α) (c d : Config k q) (l : List (Config k q)) :
    IsRun sense A w (c :: d :: l) ↔
      Step sense A w c d ∧ IsRun sense A w (d :: l) := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), ?_⟩
    intro i hi
    exact h (i + 1) (Nat.succ_lt_succ hi)
  · rintro ⟨hcd, htail⟩ i hi
    cases i with
    | zero => exact hcd
    | succ i => exact htail i (Nat.lt_of_succ_lt_succ hi)

/-- A list run reaches its last configuration from its first. -/
private theorem splice_reach_of_run (sense : Bool) (A : Machine α k q)
    (w : List α) (c z : Config k q) (l : List (Config k q))
    (he : (c :: l).getLast? = some z) (hr : IsRun sense A w (c :: l)) :
    Relation.ReflTransGen (Step sense A w) c z := by
  induction l generalizing c with
  | nil =>
    change some c = some z at he
    have hc : c = z := Option.some.inj he
    subst z
    exact Relation.ReflTransGen.refl
  | cons d l ih =>
    obtain ⟨hcd, htail⟩ := (splice_run_cons sense A w c d l).mp hr
    have he' : (d :: l).getLast? = some z :=
      List.getLast?_cons_cons.symm.trans he
    exact Relation.ReflTransGen.head hcd (ih d he' htail)

/-- Reflexive-transitive reachability is witnessed by a nonempty list run. -/
private theorem splice_run_of_reach (sense : Bool) (A : Machine α k q)
    (w : List α) (c z : Config k q)
    (h : Relation.ReflTransGen (Step sense A w) c z) :
    ∃ l : List (Config k q), (c :: l).getLast? = some z ∧
      IsRun sense A w (c :: l) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨[], rfl, splice_run_singleton sense A w z⟩
  | @head x y hxy _hrest ih =>
    obtain ⟨l, he, hr⟩ := ih
    exact ⟨y :: l, List.getLast?_cons_cons.trans he,
      (splice_run_cons sense A w x y l).mpr ⟨hxy, hr⟩⟩

/-- Acceptance by a run given as a list. -/
theorem accepts_iff_exists_run (sense : Bool) (A : Machine α k q) (w : List α) :
    Accepts sense A w ↔
      ∃ (ρ : List (Config k q)) (c : Config k q), ρ.head? = some (initial A) ∧
        ρ.getLast? = some c ∧ IsRun sense A w ρ ∧ A.halt c.state = some true := by
  constructor
  · rintro ⟨c, hreach, ha⟩
    obtain ⟨l, he, hr⟩ := splice_run_of_reach sense A w (initial A) c hreach
    exact ⟨initial A :: l, c, rfl, he, hr, ha⟩
  · rintro ⟨ρ, c, hh, he, hr, ha⟩
    cases ρ with
    | nil => simp at hh
    | cons d l =>
      change some d = some (initial A) at hh
      have hd : d = initial A := Option.some.inj hh
      subst d
      exact ⟨c, splice_reach_of_run sense A w (initial A) c l he hr, ha⟩

/-- Agreement on every cell whose type occurs among the heads of the
given configuration. The layout includes the endmarker. -/
private def spliceAgreement (ty : ℕ → ℕ) (c : Config k q)
    (w v : List α) : Prop :=
  ∀ p, (∃ i, ty p = ty (c.pos i)) → v[p]? = w[p]?

private theorem splice_agreement_of_type (ty : ℕ → ℕ) (c d : Config k q)
    (w v : List α) (he : typeVec ty d = typeVec ty c)
    (ha : spliceAgreement ty c w v) : spliceAgreement ty d w v := by
  rintro p ⟨i, hi⟩
  exact ha p ⟨i, hi.trans (congrFun he i)⟩

private theorem splice_step_of_agreement (sense : Bool) (A : Machine α k q)
    (ty : ℕ → ℕ) (c d : Config k q) (w v : List α)
    (hl : w.length = v.length) (ha : spliceAgreement ty c w v)
    (hs : Step sense A w c d) : Step sense A v c d :=
  step_congr sense A hl c d (fun i => (ha (c.pos i) ⟨i, rfl⟩).symm) hs

/-- Replacing the anchor by another configuration of the same type
does not alter the list of configurations kept from a given tail. -/
private theorem splice_patternAux_same (ty : ℕ → ℕ) (c d : Config k q)
    (he : typeVec ty d = typeVec ty c) (l : List (Config k q)) :
    patternAux ty c l = patternAux ty d l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [patternAux, he, ih]

/-- Replay certificate for the pattern with first configuration c and
remaining entries ps. A nonterminal block reaches the next kept
configuration on any same-length tape agreeing on the current types.
The final block reaches an accepting configuration under that same
local agreement condition. There is no requirement that the final
configuration be recorded in the pattern. -/
private def spliceReplay (sense : Bool) (A : Machine α k q)
    (ty : ℕ → ℕ) (w : List α) : Config k q → List (Config k q) → Prop
  | c, [] =>
    ∀ v : List α, w.length = v.length → spliceAgreement ty c w v →
      ∃ z, Relation.ReflTransGen (Step sense A v) c z ∧ A.halt z.state = some true
  | c, d :: ps =>
    (∀ v : List α, w.length = v.length → spliceAgreement ty c w v →
      Relation.ReflTransGen (Step sense A v) c d) ∧
      spliceReplay sense A ty w d ps

/-- A step with unchanged type vector extends the current block
rather than creating a new pattern entry. -/
private theorem splice_replay_prepend (sense : Bool) (A : Machine α k q)
    (ty : ℕ → ℕ) (w : List α) (c d : Config k q) (ps : List (Config k q))
    (he : typeVec ty d = typeVec ty c) (hs : Step sense A w c d)
    (hr : spliceReplay sense A ty w d ps) : spliceReplay sense A ty w c ps := by
  cases ps with
  | nil =>
    simp only [spliceReplay] at hr ⊢
    intro v hl ha
    obtain ⟨z, hz, hacc⟩ :=
      hr v hl (splice_agreement_of_type ty c d w v he ha)
    exact ⟨z, Relation.ReflTransGen.head
      (splice_step_of_agreement sense A ty c d w v hl ha hs) hz, hacc⟩
  | cons e ps =>
    simp only [spliceReplay] at hr ⊢
    refine ⟨?_, hr.2⟩
    intro v hl ha
    exact Relation.ReflTransGen.head
      (splice_step_of_agreement sense A ty c d w v hl ha hs)
      (hr.1 v hl (splice_agreement_of_type ty c d w v he ha))

/-- Every accepting list run has a replay certificate on its pattern.
Induction on the tail either extends the first block (equal types)
or creates a one-transition first block ending at the next kept
configuration (different types). -/
private theorem splice_replay_of_run (sense : Bool) (A : Machine α k q)
    (ty : ℕ → ℕ) (w : List α) (c z : Config k q) (l : List (Config k q))
    (he : (c :: l).getLast? = some z) (hr : IsRun sense A w (c :: l))
    (ha : A.halt z.state = some true) :
    spliceReplay sense A ty w c (patternAux ty c l) := by
  induction l generalizing c with
  | nil =>
    change some c = some z at he
    have hc : c = z := Option.some.inj he
    subst z
    change ∀ v : List α, w.length = v.length → spliceAgreement ty c w v →
      ∃ e, Relation.ReflTransGen (Step sense A v) c e ∧ A.halt e.state = some true
    intro v _ _
    exact ⟨c, Relation.ReflTransGen.refl, ha⟩
  | cons d l ih =>
    obtain ⟨hcd, htail⟩ := (splice_run_cons sense A w c d l).mp hr
    have he' : (d :: l).getLast? = some z := List.getLast?_cons_cons.symm.trans he
    have hcert := ih d he' htail
    by_cases ht : typeVec ty d = typeVec ty c
    · rw [patternAux, if_pos ht, splice_patternAux_same ty c d ht l]
      exact splice_replay_prepend sense A ty w c d (patternAux ty d l) ht hcd hcert
    · rw [patternAux, if_neg ht]
      change (∀ v : List α, w.length = v.length → spliceAgreement ty c w v →
        Relation.ReflTransGen (Step sense A v) c d) ∧
        spliceReplay sense A ty w d (patternAux ty d l)
      exact ⟨fun v hl hag =>
        Relation.ReflTransGen.single (splice_step_of_agreement sense A ty c d w v hl hag hcd),
        hcert⟩

/-- Join two certificates on the same pattern by choosing a replayable
block independently at each kept configuration. The endpoints of
adjacent blocks coincide as full configurations, not merely as type
vectors. At the final block either certificate supplies acceptance. -/
private theorem splice_join_replays (sense : Bool) (A : Machine α k q)
    (ty : ℕ → ℕ) (w1 w2 w3 : List α)
    (hl1 : w1.length = w3.length) (hl2 : w2.length = w3.length)
    (c : Config k q) (ps : List (Config k q))
    (hr1 : spliceReplay sense A ty w1 c ps)
    (hr2 : spliceReplay sense A ty w2 c ps)
    (hsplit : ∀ d ∈ c :: ps, spliceAgreement ty d w1 w3 ∨ spliceAgreement ty d w2 w3) :
    ∃ z, Relation.ReflTransGen (Step sense A w3) c z ∧ A.halt z.state = some true := by
  induction ps generalizing c with
  | nil =>
    simp only [spliceReplay] at hr1 hr2
    rcases hsplit c (List.mem_cons_self) with h | h
    · exact hr1 w3 hl1 h
    · exact hr2 w3 hl2 h
  | cons d ps ih =>
    simp only [spliceReplay] at hr1 hr2
    have hcd : Relation.ReflTransGen (Step sense A w3) c d := by
      rcases hsplit c (List.mem_cons_self) with h | h
      · exact hr1.1 w3 hl1 h
      · exact hr2.1 w3 hl2 h
    have htail : ∀ e ∈ d :: ps, spliceAgreement ty e w1 w3 ∨
        spliceAgreement ty e w2 w3 :=
      fun e he => hsplit e (List.mem_cons_of_mem c he)
    obtain ⟨z, hz, ha⟩ := ih d hr1.2 hr2.2 htail
    exact ⟨z, hcd.trans hz, ha⟩

/-- Splice lemma. Two accepting runs on words w1 and w2 of equal length have the same
pattern for the layout ty. The tape w3 of the same length agrees, for each configuration c
of that common pattern, either with w1 or with w2 on all cells whose type occurs among the
head types of c. Then A accepts w3. -/
theorem splice_accepts (sense : Bool) (A : Machine α k q) (ty : ℕ → ℕ)
    (w1 w2 w3 : List α) (hl1 : w1.length = w3.length) (hl2 : w2.length = w3.length)
    (ρ1 ρ2 : List (Config k q)) (c1 c2 : Config k q)
    (h1 : ρ1.head? = some (initial A)) (e1 : ρ1.getLast? = some c1)
    (r1 : IsRun sense A w1 ρ1) (a1 : A.halt c1.state = some true)
    (h2 : ρ2.head? = some (initial A)) (e2 : ρ2.getLast? = some c2)
    (r2 : IsRun sense A w2 ρ2) (a2 : A.halt c2.state = some true)
    (hpat : pattern ty ρ1 = pattern ty ρ2)
    (hsplit : ∀ c ∈ pattern ty ρ1,
      (∀ p, (∃ i, ty p = ty (c.pos i)) → w3[p]? = w1[p]?) ∨
      (∀ p, (∃ i, ty p = ty (c.pos i)) → w3[p]? = w2[p]?)) :
    Accepts sense A w3 := by
  cases ρ1 with
  | nil => simp at h1
  | cons d1 l1 =>
    cases ρ2 with
    | nil => simp at h2
    | cons d2 l2 =>
      change some d1 = some (initial A) at h1
      change some d2 = some (initial A) at h2
      have hd1 : d1 = initial A := Option.some.inj h1
      have hd2 : d2 = initial A := Option.some.inj h2
      subst d1
      subst d2
      change initial A :: patternAux ty (initial A) l1 =
        initial A :: patternAux ty (initial A) l2 at hpat
      have htail : patternAux ty (initial A) l1 = patternAux ty (initial A) l2 :=
        congrArg List.tail hpat
      have hc1 := splice_replay_of_run sense A ty w1 (initial A) c1 l1 e1 r1 a1
      have hc2 := splice_replay_of_run sense A ty w2 (initial A) c2 l2 e2 r2 a2
      rw [← htail] at hc2
      exact splice_join_replays sense A ty w1 w2 w3 hl1 hl2 (initial A)
        (patternAux ty (initial A) l1) hc1 hc2 hsplit

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.step_congr
#print axioms Agafonov.MultiheadLanguage.accepts_iff_exists_run
#print axioms Agafonov.MultiheadLanguage.splice_accepts
