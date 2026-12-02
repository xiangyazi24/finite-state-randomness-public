import Agafonov.Becher.A3LineFair
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Full-buffer schedules

Álvarez, Becher and Carton (2019), Lemmas 9–10.
Finite paths record the consumed word on each tape. Reconstruct the
buffer contents backwards from those words and the terminal buffers.
The stationary law is obtained by summing over incoming refill pairs.
-/

namespace Agafonov.Becher.A3

open scoped BigOperators Matrix Classical

private inductive TapePath {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (r : Q) :
    Q → List (Fin a) → List (Fin b) → Prop
  | nil : TapePath M r r [] []
  | left {p s : Q} {c : Fin a} {U : List (Fin a)} {V : List (Fin b)}
      (h : M.target p (.inl c) = some s) (path : TapePath M r s U V) :
      TapePath M r p (c :: U) V
  | right {p s : Q} {c : Fin b} {U : List (Fin a)} {V : List (Fin b)}
      (h : M.target p (.inr c) = some s) (path : TapePath M r s U V) :
      TapePath M r p U (c :: V)

private theorem tapePath_append {a b : ℕ} {Q : Type}
    {M : CompleteDriver a b Q} {p r s : Q}
    {U U' : List (Fin a)} {V V' : List (Fin b)}
    (h : TapePath M r p U V) (h' : TapePath M s r U' V') :
    TapePath M s p (U ++ U') (V ++ V') := by
  induction h with
  | nil => exact h'
  | left he _ ih => exact .left he ih
  | right he _ ih => exact .right he ih

private theorem tapePath_of_reaches {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) {p q : Q} (h : M.Reaches p q) :
    ∃ U V, TapePath M q p U V := by
  change Relation.ReflTransGen M.Adj p q at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],[],.nil⟩
  | head hadj _ ih =>
    obtain ⟨c,hc⟩ := hadj
    obtain ⟨U,V,hp⟩ := ih
    cases c with
    | inl c => exact ⟨c::U,V,.left hc hp⟩
    | inr c => exact ⟨U,c::V,.right hc hp⟩

private theorem target_left_exists {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (p : Q) (c : Fin a) (hp : M.leftSide p) :
    ∃ r, M.target p (.inl c) = some r := by
  cases ht : M.table p with
  | inl f => exact ⟨f c,by simp [CompleteDriver.target,ht]⟩
  | inr f => simp [CompleteDriver.leftSide,ht] at hp

private theorem target_right_exists {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (p : Q) (c : Fin b) (hp : ¬ M.leftSide p) :
    ∃ r, M.target p (.inr c) = some r := by
  cases ht : M.table p with
  | inl f => simp [CompleteDriver.leftSide,ht] at hp
  | inr f => exact ⟨f c,by simp [CompleteDriver.target,ht]⟩

/-- Stop a routing path at its first left-reading state. -/
private theorem route_left {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) {p q : Q} (h : M.Reaches p q)
    (hq : M.leftSide q) :
    ∃ r V, M.leftSide r ∧ TapePath M r p [] V := by
  change Relation.ReflTransGen M.Adj p q at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨q,[],hq,.nil⟩
  | @head p s hadj _ ih =>
    cases ht : M.table p with
    | inl f => exact ⟨p,[],by simp [CompleteDriver.leftSide,ht],.nil⟩
    | inr f =>
      obtain ⟨r,V,hr,hp⟩ := ih
      obtain ⟨c,hc⟩ := hadj
      cases c with
      | inl c => simp [CompleteDriver.target,ht] at hc
      | inr c => exact ⟨r,c::V,hr,.right hc hp⟩

/-- Stop a routing path at its first right-reading state. -/
private theorem route_right {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) {p q : Q} (h : M.Reaches p q)
    (hq : ¬ M.leftSide q) :
    ∃ r U, ¬ M.leftSide r ∧ TapePath M r p U [] := by
  change Relation.ReflTransGen M.Adj p q at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨q,[],hq,.nil⟩
  | @head p s hadj _ ih =>
    cases ht : M.table p with
    | inl f =>
      obtain ⟨r,U,hr,hp⟩ := ih
      obtain ⟨c,hc⟩ := hadj
      cases c with
      | inl c => exact ⟨r,c::U,hr,.left hc hp⟩
      | inr c => simp [CompleteDriver.target,ht] at hc
    | inr f => exact ⟨p,[],by simp [CompleteDriver.leftSide,ht],.nil⟩

/-- Lemma 9: a path to any specified control can consume prescribed
initial words on both tapes, provided the respective tapes are active.
Routing while one demand is empty only consumes unconstrained letters. -/
private theorem tapePath_prefixes {a b : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (hsc : M.StronglyConnected)
    (q : Q) (n : ℕ) :
    ∀ (p : Q) (U : List (Fin a)) (V : List (Fin b)),
      U.length + V.length ≤ n →
      (U ≠ [] → ∃ r, M.leftSide r) →
      (V ≠ [] → ∃ r, ¬ M.leftSide r) →
      ∃ U' V', TapePath M q p (U ++ U') (V ++ V') := by
  induction n with
  | zero =>
    intro p U V hlen _ _
    have hU : U.length = 0 := by omega
    have hV : V.length = 0 := by omega
    have hUn : U = [] := List.length_eq_zero_iff.mp hU
    have hVn : V = [] := List.length_eq_zero_iff.mp hV
    subst U
    subst V
    exact tapePath_of_reaches M (hsc p q)
  | succ n ih =>
    intro p U V hlen hL hR
    cases U with
    | nil =>
      cases V with
      | nil => exact tapePath_of_reaches M (hsc p q)
      | cons c V =>
        obtain ⟨s,hs⟩ := hR (by simp)
        obtain ⟨r,W,hr,hroute⟩ := route_right M (hsc p s) hs
        obtain ⟨z,hz⟩ := target_right_exists M r c hr
        have hlen' : ([] : List (Fin a)).length + V.length ≤ n := by
          simp only [List.length_cons,List.length_nil] at hlen
          change 0 + V.length ≤ n
          omega
        obtain ⟨U',V',hp⟩ := ih z [] V hlen'
          (fun hn => (hn rfl).elim) (fun _ => ⟨s,hs⟩)
        have hstep : TapePath M q r U' (c :: (V ++ V')) := .right hz hp
        have hcat : TapePath M q p (W ++ U') ([] ++ (c :: (V ++ V'))) :=
          tapePath_append hroute hstep
        exact ⟨W ++ U',V',hcat⟩
    | cons c U =>
      cases V with
      | nil =>
        obtain ⟨s,hs⟩ := hL (by simp)
        obtain ⟨r,W,hr,hroute⟩ := route_left M (hsc p s) hs
        obtain ⟨z,hz⟩ := target_left_exists M r c hr
        have hlen' : U.length + ([] : List (Fin b)).length ≤ n := by
          simp only [List.length_cons,List.length_nil] at hlen
          change U.length + 0 ≤ n
          omega
        obtain ⟨U',V',hp⟩ := ih z U [] hlen'
          (fun _ => ⟨s,hs⟩) (fun hn => (hn rfl).elim)
        have hstep : TapePath M q r (c :: (U ++ U')) V' := .left hz hp
        have hcat : TapePath M q p ([] ++ (c :: (U ++ U'))) (W ++ V') :=
          tapePath_append hroute hstep
        exact ⟨U',W ++ V',hcat⟩
      | cons d V =>
        cases ht : M.table p with
        | inl f =>
          have hlen' : U.length + (d::V).length ≤ n := by
            simp only [List.length_cons] at hlen ⊢
            omega
          obtain ⟨U',V',hp⟩ := ih (f c) U (d::V) hlen'
            (fun _ => hL (by simp)) hR
          exact ⟨U',V',.left (by simp [CompleteDriver.target,ht]) hp⟩
        | inr f =>
          have hlen' : (c::U).length + V.length ≤ n := by
            simp only [List.length_cons] at hlen ⊢
            omega
          obtain ⟨U',V',hp⟩ := ih (f d) (c::U) V hlen' hL
            (fun _ => hR (by simp))
          exact ⟨U',V',.right (by simp [CompleteDriver.target,ht]) hp⟩

private theorem tapePath_left_only {a b : ℕ} {Q : Type}
    {M : CompleteDriver a b Q} (hL : ∀ p, M.leftSide p)
    {r p : Q} {U : List (Fin a)} {V : List (Fin b)}
    (h : TapePath M r p U V) : V = [] := by
  induction h with
  | nil => rfl
  | left _ _ ih => exact ih
  | @right p s c U V he _ _ =>
    have hp := hL p
    cases ht : M.table p with
    | inl f => simp [CompleteDriver.target,ht] at he
    | inr f => simp [CompleteDriver.leftSide,ht] at hp

private theorem tapePath_right_only {a b : ℕ} {Q : Type}
    {M : CompleteDriver a b Q} (hR : ∀ p, ¬ M.leftSide p)
    {r p : Q} {U : List (Fin a)} {V : List (Fin b)}
    (h : TapePath M r p U V) : U = [] := by
  induction h with
  | nil => rfl
  | @left p s c U V he _ _ =>
    have hp := hR p
    cases ht : M.table p with
    | inl f => simp [CompleteDriver.leftSide,ht] at hp
    | inr f => simp [CompleteDriver.target,ht] at he
  | right _ _ ih => exact ih

/-- The length-k window of a consumed word followed by a terminal
buffer. The default is unreachable on every index of the window. -/
def pathBuffer {α : Type} {k : ℕ} (w : List α) (u : Fin k → α) :
    Fin k → α :=
  fun i => ((w ++ List.ofFn u)[i.val]?).getD (u i)

private theorem pathBuffer_spec {α : Type} {k : ℕ}
    (w : List α) (u : Fin k → α) (i : Fin k) :
    (w ++ List.ofFn u)[i.val]? = some (pathBuffer w u i) := by
  have hi : i.val < (w ++ List.ofFn u).length := by
    rw [List.length_append,List.length_ofFn]
    have h := i.isLt
    omega
  unfold pathBuffer
  cases he : (w ++ List.ofFn u)[i.val]? with
  | none =>
      have hge : (w ++ List.ofFn u).length ≤ i.val :=
        List.getElem?_eq_none_iff.mp he
      exact (Nat.not_le_of_lt hi hge).elim
  | some _ => rfl

/-- A window with no consumed letters is the terminal buffer. -/
theorem pathBuffer_nil {α : Type} {k : ℕ} (u : Fin k → α) :
    pathBuffer [] u = u := by
  funext i
  have h := pathBuffer_spec [] u i
  change (List.ofFn u)[i.val]? = some (pathBuffer [] u i) at h
  rw [List.getElem?_ofFn,dif_pos i.isLt] at h
  exact (Option.some.inj h).symm

private theorem pathBuffer_prefix {α : Type} {k : ℕ}
    (w u : Fin k → α) (W : List α) :
    pathBuffer (List.ofFn w ++ W) u = w := by
  funext i
  have h := pathBuffer_spec (List.ofFn w ++ W) u i
  rw [List.append_assoc] at h
  have hi : i.val < (List.ofFn w).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [List.getElem?_append_left hi,List.getElem?_ofFn,dif_pos i.isLt] at h
  exact (Option.some.inj h).symm

/-- A nonempty consumed word supplies the initial buffered letter. -/
theorem pathBuffer_head {α : Type} {k : ℕ} (hk : 0 < k)
    (c : α) (w : List α) (u : Fin k → α) :
    pathBuffer (c::w) u ⟨0,hk⟩ = c := rfl

/-- Refill shifts the reconstructed window to the next consumed position. -/
theorem pathBuffer_refill {α : Type} {k : ℕ} (hk : 0 < k)
    (c : α) (w : List α) (u : Fin k → α) :
    refill (pathBuffer (c::w) u) (pathBuffer w u ⟨k-1,by omega⟩) =
      pathBuffer w u := by
  funext i
  by_cases h : i.val + 1 < k
  · simp only [refill,dif_pos h]
    have hh := pathBuffer_spec (c::w) u ⟨i.val+1,h⟩
    change (c :: (w ++ List.ofFn u))[i.val+1]? =
      some (pathBuffer (c::w) u ⟨i.val+1,h⟩) at hh
    rw [List.getElem?_cons_succ,pathBuffer_spec w u i] at hh
    exact (Option.some.inj hh).symm
  · simp only [refill,dif_neg h]
    have hi := i.isLt
    have he : (⟨k-1,by omega⟩ : Fin k) = i := by
      apply Fin.ext
      change k - 1 = i.val
      omega
    exact congrArg (pathBuffer w u) he

/-- Every labelled path has a full-buffer realization, with the
initial buffers reconstructed from its words and its terminal buffers. -/
private theorem tapePath_realize {a b k l : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (hk : 0 < k) (hl : 0 < l)
    (u₀ : Fin k → Fin a) (v₀ : Fin l → Fin b)
    (u : Fin k → Fin a) (v : Fin l → Fin b)
    {p r : Q} {U : List (Fin a)} {V : List (Fin b)}
    (h : TapePath M r p U V) :
    (fullBuffer M hk hl u₀ v₀).Reaches (p,pathBuffer U u,pathBuffer V v)
      (r,u,v) := by
  induction h with
  | nil =>
    rw [pathBuffer_nil,pathBuffer_nil]
    exact Relation.ReflTransGen.refl
  | @left p s c U V he _ ih =>
    apply Relation.ReflTransGen.head _ ih
    refine ⟨.inl (pathBuffer U u ⟨k-1,by omega⟩),?_⟩
    cases ht : M.table p with
    | inl f =>
      have hf : f c = s := by simpa [CompleteDriver.target,ht] using he
      simp [CompleteDriver.target,fullBuffer,ht,pathBuffer_head hk,
        pathBuffer_refill hk,hf]
    | inr f => simp [CompleteDriver.target,ht] at he
  | @right p s c U V he _ ih =>
    apply Relation.ReflTransGen.head _ ih
    refine ⟨.inr (pathBuffer V v ⟨l-1,by omega⟩),?_⟩
    cases ht : M.table p with
    | inl f => simp [CompleteDriver.target,ht] at he
    | inr f =>
      have hf : f c = s := by simpa [CompleteDriver.target,ht] using he
      simp [CompleteDriver.target,fullBuffer,ht,pathBuffer_head hl,
        pathBuffer_refill hl,hf]

private theorem buffer_both_connected {a b k l : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (hk : 0 < k) (hl : 0 < l)
    (u₀ : Fin k → Fin a) (v₀ : Fin l → Fin b)
    (hsc : M.StronglyConnected) (hB : M.BothTypes) :
    (fullBuffer M hk hl u₀ v₀).StronglyConnected := by
  rintro ⟨p,U,V⟩ ⟨r,u,v⟩
  obtain ⟨W,Z,hp⟩ := tapePath_prefixes M hsc r (k+l) p
    (List.ofFn U) (List.ofFn V) (by simp)
    (fun _ => hB.1) (fun _ => hB.2)
  have h := tapePath_realize M hk hl u₀ v₀ u v hp
  rw [pathBuffer_prefix,pathBuffer_prefix] at h
  exact h

private theorem buffer_left_class {a b k l : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (hk : 0 < k) (hl : 0 < l)
    (u₀ : Fin k → Fin a) (v₀ : Fin l → Fin b)
    (hsc : M.StronglyConnected) (hL : ∀ p, M.leftSide p)
    (v : Fin l → Fin b) :
    (fullBuffer M hk hl u₀ v₀).ClosedClass {s | s.2.2 = v} := by
  refine ⟨⟨(M.start,u₀,v),rfl⟩,?_,?_⟩
  · rintro ⟨p,U,V⟩ hp ⟨r,u,z⟩ hr
    change V = v at hp
    change z = v at hr
    subst V
    subst z
    obtain ⟨W,Z,hp⟩ := tapePath_prefixes M hsc r k p (List.ofFn U) []
      (by simp) (fun _ => ⟨M.start,hL M.start⟩) (fun hn => (hn rfl).elim)
    have hz : Z = [] := tapePath_left_only hL hp
    subst Z
    have h := tapePath_realize M hk hl u₀ v₀ u v hp
    change (fullBuffer M hk hl u₀ v₀).Reaches
      (p,pathBuffer (List.ofFn U ++ W) u,pathBuffer [] v) (r,u,v) at h
    rw [pathBuffer_prefix,pathBuffer_nil] at h
    exact h
  · rintro ⟨p,U,V⟩ hp ⟨r,u,z⟩ ⟨c,hc⟩
    change V = v at hp
    change z = v
    have hh := hL p
    cases ht : M.table p with
    | inr f => simp [CompleteDriver.leftSide,ht] at hh
    | inl f =>
      cases c with
      | inr c => simp [CompleteDriver.target,fullBuffer,ht] at hc
      | inl c =>
        have he : (f (U ⟨0,hk⟩),refill U c,V) = (r,u,z) := by
          apply Option.some.inj
          simpa only [CompleteDriver.target,fullBuffer,ht] using hc
        exact (congrArg (fun s : BufferedState a b k l Q => s.2.2) he).symm.trans hp

private theorem buffer_right_class {a b k l : ℕ} {Q : Type}
    (M : CompleteDriver a b Q) (hk : 0 < k) (hl : 0 < l)
    (u₀ : Fin k → Fin a) (v₀ : Fin l → Fin b)
    (hsc : M.StronglyConnected) (hR : ∀ p, ¬ M.leftSide p)
    (u : Fin k → Fin a) :
    (fullBuffer M hk hl u₀ v₀).ClosedClass {s | s.2.1 = u} := by
  refine ⟨⟨(M.start,u,v₀),rfl⟩,?_,?_⟩
  · rintro ⟨p,U,V⟩ hp ⟨r,z,v⟩ hr
    change U = u at hp
    change z = u at hr
    subst U
    subst z
    obtain ⟨W,Z,hp⟩ := tapePath_prefixes M hsc r l p [] (List.ofFn V)
      (by simp) (fun hn => (hn rfl).elim) (fun _ => ⟨M.start,hR M.start⟩)
    have hw : W = [] := tapePath_right_only hR hp
    subst W
    have h := tapePath_realize M hk hl u₀ v₀ u v hp
    change (fullBuffer M hk hl u₀ v₀).Reaches
      (p,pathBuffer [] u,pathBuffer (List.ofFn V ++ Z) v) (r,u,v) at h
    rw [pathBuffer_nil,pathBuffer_prefix] at h
    exact h
  · rintro ⟨p,U,V⟩ hp ⟨r,z,v⟩ ⟨c,hc⟩
    change U = u at hp
    change z = u
    have hh := hR p
    cases ht : M.table p with
    | inl f => simp [CompleteDriver.leftSide,ht] at hh
    | inr f =>
      cases c with
      | inl c => simp [CompleteDriver.target,fullBuffer,ht] at hc
      | inr c =>
        have he : (f (V ⟨0,hl⟩),U,refill V c) = (r,z,v) := by
          apply Option.some.inj
          simpa only [CompleteDriver.target,fullBuffer,ht] using hc
        exact (congrArg (fun s : BufferedState a b k l Q => s.2.1) he).symm.trans hp

/-- Lemma 9 with the one-active-tape correction: the full-buffer
graph is connected when both tapes are active, and otherwise each
inactive-buffer slice is a closed class. -/
theorem lookaheadConnectivityStatement_holds : lookaheadConnectivityStatement := by
  intro a b _ha _hb q k l hk hl M hsc u v
  exact ⟨buffer_both_connected M hk hl u v hsc,
    buffer_left_class M hk hl u v hsc,buffer_right_class M hk hl u v hsc⟩

end Agafonov.Becher.A3

#print axioms Agafonov.Becher.A3.pathBuffer_nil
#print axioms Agafonov.Becher.A3.pathBuffer_head
#print axioms Agafonov.Becher.A3.pathBuffer_refill
#print axioms Agafonov.Becher.A3.lookaheadConnectivityStatement_holds
