module
public import Agafonov.Algthermo.Heads.SelectorClockBands
@[expose] public section

/-!
# Physical labels and read-before counters of a selector run

The two actual physical segments compared in *Selection-based
multi-head Kamae–Weiss* (§3.14.12) read their leader on every
round and query a new corridor letter only on advances. Private
raw dummy bits on holds complete the paired free labels.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

/-- The actual physical selector's pre-read motion decision. -/
def selectorPhysicalMove {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (n : ℕ) : Bool :=
  let s := selectorFreeState R x n
  (R.step s.1 (fun _ => s.2,x n)).2 0

/-- The tail position increases by exactly the selected motion bit. -/
theorem selectorPhysicalMove_position {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x : ℕ → Fin 2) (n : ℕ) :
    (R.run x (n+1)).2 0 = (R.run x n).2 0+(selectorPhysicalMove R x n).toNat := by
  have hv : (fun i : Fin 1 => x ((R.run x n).2 i)) = fun _ => x ((R.run x n).2 0) := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  unfold selectorPhysicalMove selectorFreeState
  rw [SelectionRule.run]
  change _ + ((R.step (R.run x n).1 (fun i => x ((R.run x n).2 i),x n)).2 0).toNat = _
  rw [hv]

/-- The second letter is new corridor data on advances and an
independent dummy letter on holds. -/
def selectorPhysicalLabel {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x dummy : ℕ → Fin 2) (n : ℕ) : Fin 2 × Fin 2 :=
  (x n,if selectorPhysicalMove R x n then x ((R.run x (n+1)).2 0) else dummy n)

/-- Changing ignored hold labels leaves the physical successor unchanged. -/
theorem selectorPhysicalLabel_step {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x dummy : ℕ → Fin 2) (n : ℕ) :
    freeSelectorStep R (selectorFreeState R x n) (selectorPhysicalLabel R x dummy n) =
      selectorFreeState R x (n+1) := by
  rw [selectorFreeState_succ R x n]
  unfold selectorPhysicalLabel freeSelectorStep
  change (_, if selectorPhysicalMove R x n then (if selectorPhysicalMove R x n then _ else _) else _) =
    (_, if selectorPhysicalMove R x n then _ else _)
  cases selectorPhysicalMove R x n <;> rfl

/-- The prescribed physical word between two physical times, including the dummy labels. -/
def selectorPhysicalHistory {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x dummy : ℕ → Fin 2) (a n : ℕ) : List (Fin 2 × Fin 2) :=
  prefixList (fun j => selectorPhysicalLabel R x dummy (a+j)) n

/-- This word has exactly the stated physical duration. -/
theorem selectorPhysicalHistory_length {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x dummy : ℕ → Fin 2) (a n : ℕ) : (selectorPhysicalHistory R x dummy a n).length = n :=
  prefix_length _ _

/-- Cutting the physical word at an earlier physical round gives the
history of the same run up to that round. -/
theorem selectorPhysicalHistory_take {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x dummy : ℕ → Fin 2) (a n k : ℕ) (hk : k ≤ n) :
    (selectorPhysicalHistory R x dummy a n).take k = selectorPhysicalHistory R x dummy a k := by
  apply List.ext_getElem
  · rw [List.length_take,selectorPhysicalHistory_length,selectorPhysicalHistory_length,min_eq_left hk]
  · intro i h₀ h₁
    simp only [List.getElem_take,selectorPhysicalHistory,prefixList,List.getElem_ofFn]

/-- Free history counters agree with the actual physical state,
relative retained count, and movement of the trailer. -/
theorem selectorPhysicalHistory_state {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x dummy : ℕ → Fin 2) (a n : ℕ) (p : Bool) :
    let z := selectorFreeReadState R (selectorFreeState R x a) p (selectorPhysicalHistory R x dummy a n)
    z.vertex = selectorFreeState R x (a+n) ∧
    z.kept+retained (adaptiveFlag R x) a = p.toNat+retained (adaptiveFlag R x) (a+n) ∧
    z.moved+(R.run x a).2 0 = (R.run x (a+n)).2 0 := by
  induction n with
  | zero => simp [selectorPhysicalHistory,selectorFreeReadState]
  | succ n ih =>
      let w := selectorPhysicalHistory R x dummy a n
      let z := selectorFreeReadState R (selectorFreeState R x a) p w
      let b := selectorPhysicalLabel R x dummy (a+n)
      have he : selectorPhysicalHistory R x dummy a (n+1) = w++[b] :=
        AdaptiveMultiheadGambler.prefixList_snoc' _ _
      rw [he,selectorFreeReadState_snoc]
      dsimp only
      have hs : z.vertex = selectorFreeState R x (a+n) := ih.1
      rw [hs,selectorPhysicalLabel_step,show a+(n+1) = a+n+1 by omega]
      refine ⟨rfl,?_,?_⟩
      · have hk : z.kept+retained (adaptiveFlag R x) a = p.toNat+retained (adaptiveFlag R x) (a+n) := ih.2.1
        rw [retained_succ]
        by_cases h : adaptiveFlag R x (a+n)
        · have ha : R.accepts (selectorFreeState R x (a+n)).1 = true := h
          rw [ite_eq_left h,ha,Bool.toNat_true]
          change z.kept+1+retained (adaptiveFlag R x) a = p.toNat+(retained (adaptiveFlag R x) (a+n)+1)
          omega
        · have ha : R.accepts (selectorFreeState R x (a+n)).1 = false := by
            cases H : R.accepts (selectorFreeState R x (a+n)).1
            · rfl
            · exact (h H).elim
          rw [ite_eq_right h,ha,Bool.toNat_false]
          change z.kept+retained (adaptiveFlag R x) a = p.toNat+retained (adaptiveFlag R x) (a+n)
          exact hk
      · have hm : z.moved+(R.run x a).2 0 = (R.run x (a+n)).2 0 := ih.2.2
        rw [selectorPhysicalMove_position]
        change z.moved+(selectorPhysicalMove R x (a+n)).toNat+(R.run x a).2 0 = _
        omega

/-- A physical cut at the next designated retained rank is a
marked pre-read boundary in the free history. -/
theorem selectorPhysicalHistory_boundary {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x dummy : ℕ → Fin 2) (a n B : ℕ) (p : Bool)
    (hflag : adaptiveFlag R x (a+n))
    (hcount : retained (adaptiveFlag R x) (a+n) = retained (adaptiveFlag R x) a+2*B) :
    selectorClockBoundary R (selectorFreeState R x a) p B (selectorPhysicalHistory R x dummy a n) := by
  apply (selectorSharedStop_iff R _ p B _).mpr
  have hs := selectorPhysicalHistory_state R x dummy a n p
  refine ⟨?_,?_⟩
  · rw [hs.1]
    exact hflag
  · have H := hs.2.1
    omega

/-- A common free root is queried exactly at its designated
physical retained rank, measured relative to the entering rank. -/
theorem selectorPhysicalHistory_shared {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (x dummy : ℕ → Fin 2) (a i k : ℕ) (p : Bool) :
    selectorPairedRoot p (selectorFreeLeaderRoot R (selectorFreeState R x a) p
      (selectorPhysicalHistory R x dummy a i)) = .inl k ↔
    adaptiveFlag R x (a+i) ∧ retained (adaptiveFlag R x) (a+i) = retained (adaptiveFlag R x) a+2*k := by
  let w := selectorPhysicalHistory R x dummy a i
  let z := selectorFreeReadState R (selectorFreeState R x a) p w
  have hs := selectorPhysicalHistory_state R x dummy a i p
  rw [selectorPairedLeader_shared_iff]
  change (R.accepts z.vertex.1 = true ∧ z.kept%2 = p.toNat ∧
    (selectorSharedWord R (selectorFreeState R x a) p w).length = k) ↔ _
  rw [hs.1,selectorSharedWord_length]
  have hc : z.kept = p.toNat+selectorFreeCount R (selectorFreeState R x a) w :=
    (selectorFreeReadState_vertex_count R (selectorFreeState R x a) p w).2
  have hr : z.kept+retained (adaptiveFlag R x) a = p.toNat+retained (adaptiveFlag R x) (a+i) := hs.2.1
  have hpmax : p.toNat ≤ 1 := Bool.toNat_le p
  constructor
  · rintro ⟨hf,hp,hlen⟩
    exact ⟨hf,by omega⟩
  · rintro ⟨hf,hrank⟩
    exact ⟨hf,by omega,by omega⟩

end Agafonov.Algthermo.Heads
