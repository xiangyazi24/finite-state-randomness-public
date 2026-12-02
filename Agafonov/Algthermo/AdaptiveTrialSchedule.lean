import Agafonov.Algthermo.AdaptiveTrialBets
import Agafonov.Algthermo.SelectionRanks
import Mathlib.Data.Finset.Prod

/-!
# Disjoint finite trials

A trial begins at a candidate time if the memory is idle. Its
pre-read record contains the initial state, the number of letters
already examined, and whether all of those letters have matched.
All active records have a bounded progress coordinate.
-/

namespace Agafonov.Algthermo

open scoped BigOperators Classical
noncomputable section

abbrev TrialRecord (q M : ℕ) := Fin q × Fin M × Bool
abbrev TrialMemory (q M : ℕ) := Option (TrialRecord q M)

/-- Choose the record used for the current wager, including the
first wager at an idle candidate. -/
def trialChoose {q M : ℕ} (hM : 0 < M)
    (m : TrialMemory q M) (s : Fin q) (candidate : Bool) :
    TrialMemory q M :=
  match m with
  | some r => some r
  | none => if candidate then some (s, ⟨0,hM⟩, true) else none

def trialMatch {b q M : ℕ} (W : Fin q → Fin M → Fin b)
    (r : TrialRecord q M) (a : Fin b) : Bool :=
  r.2.2 && decide (a = W r.1 r.2.1)

/-- Consume a letter and return to idle precisely at the end of a
length-M trial. -/
def trialAdvanceMemory {b q M : ℕ} (W : Fin q → Fin M → Fin b)
    (p : TrialMemory q M) (a : Fin b) : TrialMemory q M :=
  match p with
  | none => none
  | some r =>
      if h : r.2.1.val + 1 < M then
        some (r.1, ⟨r.2.1.val+1,h⟩, trialMatch W r a)
      else none

def trialMemoryRun {b q M : ℕ} (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (P : ℕ → Prop)
    (S : ℕ → Fin q) (x : ℕ → Fin b) : ℕ → TrialMemory q M
  | 0 => none
  | n+1 => trialAdvanceMemory W
      (trialChoose hM (trialMemoryRun hM W P S x n) (S n)
        (decide (P n))) (x n)

def trialPlan {b q M : ℕ} (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (P : ℕ → Prop)
    (S : ℕ → Fin q) (x : ℕ → Fin b) (n : ℕ) : TrialMemory q M :=
  trialChoose hM (trialMemoryRun hM W P S x n) (S n) (decide (P n))

theorem trialMemoryRun_succ {b q M : ℕ} (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (P : ℕ → Prop)
    (S : ℕ → Fin q) (x : ℕ → Fin b) (n : ℕ) :
    trialMemoryRun hM W P S x (n+1) =
      trialAdvanceMemory W (trialPlan hM W P S x n) (x n) := rfl

/-- No trial is started before the candidate cutoff. -/
theorem trialMemoryRun_idle_before {b q M : ℕ} (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (P : ℕ → Prop)
    (S : ℕ → Fin q) (x : ℕ → Fin b) (K : ℕ)
    (hK : ∀ n < K, ¬ P n) :
    ∀ n ≤ K, trialMemoryRun hM W P S x n = none := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro hn
      rw [trialMemoryRun_succ]
      have hp := hK n (by omega)
      simp [trialPlan, ih (by omega), trialChoose, hp, trialAdvanceMemory]

def trialProgress {q M : ℕ} (m : TrialMemory q M) : ℕ :=
  match m with
  | none => 0
  | some r => r.2.1.val

def trialFinishes {q M : ℕ} (p : TrialMemory q M) : Prop :=
  ∃ r, p = some r ∧ r.2.1.val+1 = M

def trialFails {b q M : ℕ} (W : Fin q → Fin M → Fin b)
    (p : TrialMemory q M) (a : Fin b) : Prop :=
  ∃ r, p = some r ∧ r.2.1.val+1 = M ∧ trialMatch W r a = true

theorem trialProgress_lt {q M : ℕ} (hM : 0 < M)
    (m : TrialMemory q M) : trialProgress m < M := by
  cases m with
  | none => exact hM
  | some r => exact r.2.1.isLt

private theorem trialChoice_progress {q M : ℕ} (hM : 0 < M)
    (m : TrialMemory q M) (s : Fin q) (c : Bool) :
    trialProgress (trialChoose hM m s c) = trialProgress m := by
  cases m with
  | none => cases c <;> rfl
  | some r => rfl

private theorem trialChoice_candidate {q M : ℕ} (hM : 0 < M)
    (m : TrialMemory q M) (s : Fin q) :
    trialChoose hM m s true ≠ none := by
  cases m <;> simp [trialChoose]

private theorem trialProgress_step {b q M : ℕ}
    (W : Fin q → Fin M → Fin b) (p : TrialMemory q M) (a : Fin b) :
    trialProgress (trialAdvanceMemory W p a) +
      M * (if trialFinishes p then 1 else 0) =
      trialProgress p + (if p = none then 0 else 1) := by
  cases p with
  | none => simp [trialAdvanceMemory, trialProgress, trialFinishes]
  | some r =>
      have hr := r.2.1.isLt
      by_cases h : r.2.1.val+1 < M
      · have hne : r.2.1.val+1 ≠ M := by omega
        simp [trialAdvanceMemory, h, trialFinishes, hne, trialProgress]
      · have he : r.2.1.val+1 = M := by omega
        simp [trialAdvanceMemory, trialFinishes, he, trialProgress]

/-- Every candidate consumes a step of a trial, and at most one
trial is unfinished at a physical horizon. -/
theorem trialCompleted_count_lower {b q M : ℕ} (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (P : ℕ → Prop)
    (S : ℕ → Fin q) (x : ℕ → Fin b) (n : ℕ) :
    retained P n ≤
      M * retained (fun t => trialFinishes (trialPlan hM W P S x t)) n +
      trialProgress (trialMemoryRun hM W P S x n) := by
  let p := trialPlan hM W P S x
  let m := trialMemoryRun hM W P S x
  let T : ℕ → Prop := fun t => trialFinishes (p t)
  change retained P n ≤ M * retained T n + trialProgress (m n)
  induction n with
  | zero => simp [retained, m, trialMemoryRun, trialProgress]
  | succ n ih =>
      have hstep := trialProgress_step W (p n) (x n)
      have hm : m (n+1) = trialAdvanceMemory W (p n) (x n) :=
        trialMemoryRun_succ hM W P S x n
      rw [← hm] at hstep
      have he : trialProgress (p n) = trialProgress (m n) :=
        trialChoice_progress hM _ _ _
      rw [he] at hstep
      have hc : (if P n then 1 else 0 : ℕ) ≤
          (if p n = none then 0 else 1) := by
        by_cases hp : P n
        · have hpn : p n ≠ none := by
            change trialChoose hM (m n) (S n) (decide (P n)) ≠ none
            rw [decide_eq_true hp]
            exact trialChoice_candidate hM _ _
          simp [hp,hpn]
        · simp [hp]
      change trialProgress (m (n+1)) +
        M * (if T n then 1 else 0) =
        trialProgress (m n) + (if p n = none then 0 else 1) at hstep
      rw [retained_succ, retained_succ, Nat.mul_add]
      omega

/-- A current record has an actual candidate origin, and a true
match flag certifies every already-read letter of its trial word. -/
theorem trialPlan_history {b q M : ℕ} (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (P : ℕ → Prop)
    (S : ℕ → Fin q) (x : ℕ → Fin b) :
    ∀ n (r : TrialRecord q M), trialPlan hM W P S x n = some r →
      ∃ t, t+r.2.1.val=n ∧ P t ∧ S t=r.1 ∧
        (r.2.2=true → ∀ j : Fin M, j.val<r.2.1.val →
          x (t+j.val)=W r.1 j) := by
  let p := trialPlan hM W P S x
  let m := trialMemoryRun hM W P S x
  have idle (n : ℕ) (r : TrialRecord q M) (hm : m n = none)
      (hr : p n = some r) :
      ∃ t, t+r.2.1.val=n ∧ P t ∧ S t=r.1 ∧
        (r.2.2=true → ∀ j : Fin M, j.val<r.2.1.val →
          x (t+j.val)=W r.1 j) := by
    change trialChoose hM (m n) (S n) (decide (P n)) = some r at hr
    rw [hm] at hr
    by_cases hp : P n
    · have H : (S n, (⟨0,hM⟩ : Fin M), true) = r := by
        simpa [trialChoose,hp] using hr
      subst r
      exact ⟨n, Nat.add_zero n, hp, rfl, fun _ j hj => (Nat.not_lt_zero _ hj).elim⟩
    · simp [trialChoose,hp] at hr
  intro n
  induction n with
  | zero =>
      intro r hr
      exact idle 0 r rfl hr
  | succ n ih =>
      intro r hr
      have hm : m (n+1) = trialAdvanceMemory W (p n) (x n) :=
        trialMemoryRun_succ hM W P S x n
      cases hp : p n with
      | none =>
          have hn : m (n+1) = none := hm.trans (congrArg (fun p => trialAdvanceMemory W p (x n)) hp)
          exact idle (n+1) r hn hr
      | some z =>
          by_cases h : z.2.1.val+1<M
          · let z' : TrialRecord q M :=
              (z.1,⟨z.2.1.val+1,h⟩,trialMatch W z (x n))
            have hn : m (n+1) = some z' := by
              rw [hm,hp]
              simp [trialAdvanceMemory,h,z']
            have he : z'=r := by
              change trialChoose hM (m (n+1)) (S (n+1))
                (decide (P (n+1))) = some r at hr
              rw [hn] at hr
              exact Option.some.inj hr
            subst r
            obtain ⟨t,ht,hP,hS,hmatch⟩ := ih z hp
            refine ⟨t, ?_, hP, hS, ?_⟩
            · change t+(z.2.1.val+1)=n+1
              omega
            · intro hf j hj
              change trialMatch W z (x n)=true at hf
              have flags : z.2.2=true ∧ x n=W z.1 z.2.1 := by
                simpa [trialMatch] using hf
              change j.val<z.2.1.val+1 at hj
              change x (t+j.val)=W z.1 j
              by_cases hj' : j.val<z.2.1.val
              · exact hmatch flags.1 j hj'
              · have hjz : j=z.2.1 := Fin.ext (by omega)
                rw [hjz,ht]
                exact flags.2
          · have hn : m (n+1)=none := by
              rw [hm,hp]
              simp [trialAdvanceMemory,h]
            exact idle (n+1) r hn hr

/-- An exceptional completion certifies the entire exceptional
word on a trial that started at an actual candidate. -/
theorem trialFails_word {b q M : ℕ} (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (P : ℕ → Prop)
    (S : ℕ → Fin q) (x : ℕ → Fin b) (n : ℕ)
    (hf : trialFails W (trialPlan hM W P S x n) (x n)) :
    ∃ t, t+M=n+1 ∧ P t ∧
      (∀ j : Fin M, x (t+j.val)=W (S t) j) := by
  obtain ⟨r,hr,hend,hflag⟩ := hf
  obtain ⟨t,ht,hP,hS,hmatch⟩ := trialPlan_history hM W P S x n r hr
  have flags : r.2.2=true ∧ x n=W r.1 r.2.1 := by
    simpa [trialMatch] using hflag
  refine ⟨t,by omega,hP,?_⟩
  intro j
  rw [hS]
  by_cases hj : j.val<r.2.1.val
  · exact hmatch flags.1 j hj
  · have hjr : j=r.2.1 := Fin.ext (by
      have hlt := j.isLt
      omega)
    rw [hjr,ht]
    exact flags.2

private theorem trialProgress_run_le {b q M : ℕ} (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (P : ℕ → Prop)
    (S : ℕ → Fin q) (x : ℕ → Fin b) (n k : ℕ) :
    trialProgress (trialMemoryRun hM W P S x (n+k)) ≤
      trialProgress (trialMemoryRun hM W P S x n)+k := by
  let p := trialPlan hM W P S x
  let m := trialMemoryRun hM W P S x
  change trialProgress (m (n+k)) ≤ trialProgress (m n)+k
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := trialProgress_step W (p (n+k)) (x (n+k))
      have he : trialProgress (p (n+k)) = trialProgress (m (n+k)) :=
        trialChoice_progress hM _ _ _
      have hm : m (n+k+1) = trialAdvanceMemory W (p (n+k)) (x (n+k)) :=
        trialMemoryRun_succ hM W P S x (n+k)
      have hbit : (if p (n+k)=none then 0 else 1 : ℕ) ≤ 1 := by
        split <;> omega
      have hnext : trialProgress (m (n+k+1)) ≤
          trialProgress (m (n+k))+1 := by
        calc
          _ ≤ trialProgress (m (n+k+1)) +
              M * (if trialFinishes (p (n+k)) then 1 else 0) :=
            Nat.le_add_right _ _
          _ = trialProgress (trialAdvanceMemory W (p (n+k)) (x (n+k))) +
              M * (if trialFinishes (p (n+k)) then 1 else 0) :=
            congrArg (fun z => trialProgress z +
              M * (if trialFinishes (p (n+k)) then 1 else 0)) hm
          _ = trialProgress (p (n+k)) + (if p (n+k)=none then 0 else 1) :=
            hstep
          _ = trialProgress (m (n+k)) + (if p (n+k)=none then 0 else 1) :=
            congrArg (fun z => z + (if p (n+k)=none then 0 else 1)) he
          _ ≤ _ := Nat.add_le_add_left hbit _
      change trialProgress (m (n+k+1)) ≤ trialProgress (m n)+(k+1)
      exact hnext.trans ((Nat.add_le_add_right ih 1).trans_eq
        (Nat.add_assoc _ _ _))

/-- Successive completed trials are at least M steps apart. -/
theorem trialCompletion_spacing {b q M : ℕ} (hM : 0 < M)
    (W : Fin q → Fin M → Fin b) (P : ℕ → Prop)
    (S : ℕ → Fin q) (x : ℕ → Fin b) (n t : ℕ) (hnt : n<t)
    (hn : trialFinishes (trialPlan hM W P S x n))
    (ht : trialFinishes (trialPlan hM W P S x t)) :
    n+M≤t := by
  let p := trialPlan hM W P S x
  let m := trialMemoryRun hM W P S x
  obtain ⟨r,hr,hend⟩ := hn
  obtain ⟨z,hz,hzend⟩ := ht
  have hreset : m (n+1)=none := by
    change trialMemoryRun hM W P S x (n+1)=none
    rw [trialMemoryRun_succ,hr]
    simp [trialAdvanceMemory,hend]
  have hprog : trialProgress (p t)=trialProgress (m t) :=
    trialChoice_progress hM _ _ _
  change p t=some z at hz
  rw [hz] at hprog
  change z.2.1.val=trialProgress (m t) at hprog
  have H := trialProgress_run_le hM W P S x (n+1) (t-(n+1))
  rw [Nat.add_sub_of_le (show n+1≤t by omega)] at H
  change trialProgress (m t) ≤ trialProgress (m (n+1))+(t-(n+1)) at H
  rw [hreset] at H
  change trialProgress (m t) ≤ 0+(t-(n+1)) at H
  omega

/-- Disjoint length-M trials can charge at most two completions to
any visit: one at its right endpoint and one in a subsequent interval. -/
theorem retained_disjoint_window_charge (B V : ℕ → Prop) (M n : ℕ)
    (hM : 0<M)
    (hspace : ∀ t u, t<u → B t → B u → t+M≤u)
    (h : ∀ t<n, B t → ∃ v, v≤t+1 ∧ t+1≤v+M ∧ V v) :
    retained B n ≤ 2*retained V (n+1) := by
  classical
  let S := (Finset.range n).filter B
  let T := (Finset.range (n+1)).filter V
  have hex (t : ℕ) (ht : t∈S) :
      ∃ v, v≤t+1 ∧ t+1≤v+M ∧ V v :=
    h t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
      (Finset.mem_filter.mp ht).2
  let v (t : ℕ) : ℕ := if ht : t∈S then Classical.choose (hex t ht) else 0
  have hv (t : ℕ) (ht : t∈S) :
      v t≤t+1 ∧ t+1≤v t+M ∧ V (v t) := by
    rw [show v t = Classical.choose (hex t ht) from dif_pos ht]
    exact Classical.choose_spec (hex t ht)
  let f (t : ℕ) := (v t,decide (v t=t+1))
  have hmaps : (S : Set ℕ).MapsTo f (T.product (Finset.univ : Finset Bool)) := by
    intro t ht
    have ht' : t∈S := Finset.mem_coe.mp ht
    have htn := Finset.mem_range.mp (Finset.mem_filter.mp ht').1
    obtain ⟨hlo,_,hV⟩ := hv t ht'
    have hvn : v t < n+1 := by omega
    have hvt : v t ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvn,hV⟩
    apply Finset.mem_coe.mpr
    change (v t,decide (v t=t+1)) ∈
      T.product (Finset.univ : Finset Bool)
    exact Finset.mem_product.mpr ⟨hvt,Finset.mem_univ _⟩
  have distinct (t u : ℕ) (ht : t∈S) (hu : u∈S) (htu : t<u) :
      f t≠f u := by
    intro he
    obtain ⟨htlo,_,_⟩ := hv t ht
    obtain ⟨_,huhi,_⟩ := hv u hu
    have hfirst : v t=v u := congrArg Prod.fst he
    have hsecond : decide (v t=t+1)=decide (v u=u+1) := congrArg Prod.snd he
    have hsep := hspace t u htu (Finset.mem_filter.mp ht).2
      (Finset.mem_filter.mp hu).2
    have htend : v t=t+1 := by omega
    have huend : v u≠u+1 := by
      intro huEq
      have hgap : t+1≤u :=
        (Nat.add_le_add_left (Nat.succ_le_of_lt hM) t).trans hsep
      omega
    rw [decide_eq_true htend,decide_eq_false huend] at hsecond
    cases hsecond
  have hinj : (S : Set ℕ).InjOn f := by
    intro t ht u hu he
    rcases lt_trichotomy t u with hlt | heq | hgt
    · exact (distinct t u (Finset.mem_coe.mp ht) (Finset.mem_coe.mp hu) hlt he).elim
    · exact heq
    · exact (distinct u t (Finset.mem_coe.mp hu) (Finset.mem_coe.mp ht) hgt he.symm).elim
  have H := Finset.card_le_card_of_injOn f hmaps hinj
  change S.card ≤ 2*T.card
  calc
    S.card ≤ (T.product (Finset.univ : Finset Bool)).card := H
    _ = T.card * (Finset.univ : Finset Bool).card :=
      Finset.card_product T Finset.univ
    _ = T.card * 2 := by rw [Finset.card_univ,Fintype.card_bool]
    _ = _ := Nat.mul_comm _ _

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.trialMemoryRun_succ
#print axioms Agafonov.Algthermo.trialMemoryRun_idle_before
#print axioms Agafonov.Algthermo.trialProgress_lt
#print axioms Agafonov.Algthermo.trialCompleted_count_lower
#print axioms Agafonov.Algthermo.trialPlan_history
#print axioms Agafonov.Algthermo.trialFails_word
#print axioms Agafonov.Algthermo.trialCompletion_spacing
#print axioms Agafonov.Algthermo.retained_disjoint_window_charge
