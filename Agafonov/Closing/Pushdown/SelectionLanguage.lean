import Agafonov.Algthermo.MirrorSelectionMachine

/-! A real-time pushdown can observe the current top by final-state acceptance:
each cell records the symbol immediately below it, so even a pop updates the
cached top without a silent move. This construction applies to every finite
input of the reflected-macro selector.

Theorem 8.3.
-/

namespace Agafonov.Closing.Pushdown

open Agafonov.Algthermo.Storage
open Agafonov.Algthermo.Storage.ContextFreeSelection

noncomputable section

/-- The control remembers the current top of the source stack. -/
def cacheStateCode (P : Agafonov.Algthermo.Storage.Pushdown) :
    (Fin P.states × Fin P.symbols) ≃ Fin (Fintype.card (Fin P.states × Fin P.symbols)) :=
  Fintype.equivFin _

/-- A cell records its symbol and the symbol immediately below it. -/
def cacheCellCode (P : Agafonov.Algthermo.Storage.Pushdown) :
    (Fin P.symbols × Option (Fin P.symbols)) ≃
      Fin (Fintype.card (Fin P.symbols × Option (Fin P.symbols))) :=
  Fintype.equivFin _

/-- Annotate a stack segment with the symbol that follows it. -/
def annotateCells {Γ Δ : Type} (code : Γ × Option Γ → Δ) :
    List Γ → Option Γ → List Δ
  | [], _ => []
  | a :: t, below => code (a, t.head?.or below) :: annotateCells code t below

theorem annotateCells_append {Γ Δ : Type} (code : Γ × Option Γ → Δ)
    (l t : List Γ) :
    annotateCells code (l ++ t) none =
      annotateCells code l t.head? ++ annotateCells code t none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => cases t <;> rfl
    | cons b l =>
      exact congrArg (List.cons (code (a, some b))) ih

/-- The machine's replacement transition updates both the annotated cells
and the cache, using an arbitrary cache value only on an empty-stack failure. -/
def cacheTable (P : Agafonov.Algthermo.Storage.Pushdown)
    (q : Fin (Fintype.card (Fin P.states × Fin P.symbols)))
    (a : Fin (Fintype.card (Fin P.symbols × Option (Fin P.symbols)))) :
    Option Bit → Option
      (Fin (Fintype.card (Fin P.states × Fin P.symbols)) ×
        List (Fin (Fintype.card (Fin P.symbols × Option (Fin P.symbols)))))
  | none => none
  | some b =>
    let srcQ := (cacheStateCode P).symm q
    let srcA := (cacheCellCode P).symm a
    (P.table srcQ.1 srcA.1 (some b)).map fun (q', l) =>
      ((cacheStateCode P) (q', (l.head?.or srcA.2).getD P.start.top),
        annotateCells (cacheCellCode P) l srcA.2)

/-- The compiled pushdown begins in a single annotated cell. -/
def cachedMachine (P : Agafonov.Algthermo.Storage.Pushdown) : Agafonov.Algthermo.Storage.Pushdown where
  states := Fintype.card (Fin P.states × Fin P.symbols)
  symbols := Fintype.card (Fin P.symbols × Option (Fin P.symbols))
  start := ⟨cacheStateCode P (P.start.state, P.start.top),
    cacheCellCode P (P.start.top, none), []⟩
  table := cacheTable P
  exclusive := by intro q a h; cases h

/-- Translation of a source configuration with consistent annotations. -/
def cachedConfig (P : Agafonov.Algthermo.Storage.Pushdown) (c : P.Config) : (cachedMachine P).Config :=
  ⟨cacheStateCode P (c.state, c.top), cacheCellCode P (c.top, c.tail.head?),
    annotateCells (cacheCellCode P) c.tail none⟩

theorem cachedMachine_initial (P : Agafonov.Algthermo.Storage.Pushdown) (h : P.start.tail = []) :
    (cachedMachine P).start = cachedConfig P P.start := by
  simp [cachedMachine, cachedConfig, h, annotateCells]

/-- Commutation of replacing the source top by an arbitrary list, including
the case in which the resulting stack would be empty. -/
theorem cachedReplacement (P : Agafonov.Algthermo.Storage.Pushdown) (q : Fin P.states)
    (l t : List (Fin P.symbols)) :
    (match annotateCells (cacheCellCode P) l t.head? ++
        annotateCells (cacheCellCode P) t none with
      | [] => none
      | a :: u => some (⟨cacheStateCode P (q, (l.head?.or t.head?).getD P.start.top),
                         a, u⟩ : (cachedMachine P).Config)) =
      (match l ++ t with
      | [] => none
      | a :: u => some (⟨q,a,u⟩ : P.Config)).map (cachedConfig P) := by
  cases l with
  | nil =>
    cases t with
    | nil => rfl
    | cons a t =>
      simp [annotateCells, cachedConfig]
      rfl
  | cons a l =>
    rw [← annotateCells_append]
    cases l <;> cases t <;> rfl

private theorem cachedAdvance_of_table (M : Agafonov.Algthermo.Storage.Pushdown)
    (c : M.Config) (b : Bit) (z : Fin M.states) (l : List (Fin M.symbols))
    (ht : M.table c.state c.top (some b) = some (z,l)) :
    M.control.advance c (some b) =
      (match l ++ c.tail with
       | [] => none
       | a :: u => some (StackConfig.mk z a u)) := by
  exact congrArg
    (fun entry : Option (Fin M.states × List (Fin M.symbols)) => do
      let (q', replacement) ← entry
      match replacement ++ c.tail with
      | [] => none
      | a :: u => some (StackConfig.mk q' a u)) ht

private theorem cachedAdvance_of_absent (M : Agafonov.Algthermo.Storage.Pushdown)
    (c : M.Config) (b : Bit)
    (ht : M.table c.state c.top (some b) = none) :
    M.control.advance c (some b) = none := by
  exact congrArg
    (fun entry : Option (Fin M.states × List (Fin M.symbols)) => do
      let (q', replacement) ← entry
      match replacement ++ c.tail with
      | [] => none
      | a :: u => some (StackConfig.mk q' a u)) ht

private theorem cachedAdvance_of_nil (M : Agafonov.Algthermo.Storage.Pushdown)
    (c : M.Config) (b : Bit) (z : Fin M.states) (l : List (Fin M.symbols))
    (ht : M.table c.state c.top (some b) = some (z,l))
    (hstack : l ++ c.tail = []) :
    M.control.advance c (some b) = none := by
  rw [cachedAdvance_of_table M c b z l ht]
  simp only [hstack]

private theorem cachedAdvance_of_cons (M : Agafonov.Algthermo.Storage.Pushdown)
    (c : M.Config) (b : Bit) (z : Fin M.states) (l : List (Fin M.symbols))
    (a : Fin M.symbols) (u : List (Fin M.symbols))
    (ht : M.table c.state c.top (some b) = some (z,l))
    (hstack : l ++ c.tail = a :: u) :
    M.control.advance c (some b) = some ⟨z,a,u⟩ := by
  rw [cachedAdvance_of_table M c b z l ht]
  simp only [hstack]

private theorem cachedHead_of_append_cons {Γ : Type} (l t : List Γ) (a : Γ)
    (u : List Γ) (hs : l ++ t = a :: u) :
    l.head?.or t.head? = some a := by
  cases l with
  | nil => exact congrArg List.head? hs
  | cons b l => exact congrArg List.head? hs

private theorem cachedStack_append (P : Agafonov.Algthermo.Storage.Pushdown)
    (c : P.Config) (l : List (Fin P.symbols)) :
    @List.append (Fin (cachedMachine P).symbols)
      (annotateCells (cacheCellCode P) l c.tail.head?) (cachedConfig P c).tail =
      annotateCells (cacheCellCode P) (l ++ c.tail) none := by
  change @List.append (Fin (Fintype.card (Fin P.symbols × Option (Fin P.symbols))))
    (annotateCells (cacheCellCode P) l c.tail.head?)
    (annotateCells (cacheCellCode P) c.tail none) = _
  exact (annotateCells_append (cacheCellCode P) l c.tail).symm

/-- The transition on an encoded configuration is exactly the encoded source
transition, with failure preserved. -/
theorem cachedMachine_advance (P : Agafonov.Algthermo.Storage.Pushdown) (c : P.Config) (b : Bit) :
    (cachedMachine P).control.advance (cachedConfig P c) (some b) =
      (P.control.advance c (some b)).map (cachedConfig P) := by
  cases h : P.table c.state c.top (some b) with
  | none =>
    have ht : (cachedMachine P).table (cachedConfig P c).state
        (cachedConfig P c).top (some b) = none := by
      change cacheTable P (cacheStateCode P (c.state,c.top))
        (cacheCellCode P (c.top,c.tail.head?)) (some b) = none
      simp [cacheTable, h]
    simp only [cachedAdvance_of_absent _ _ _ ht, cachedAdvance_of_absent _ _ _ h,
      Option.map_none]
  | some entry =>
    rcases entry with ⟨q,l⟩
    let q' : Fin (cachedMachine P).states :=
      cacheStateCode P (q, (l.head?.or c.tail.head?).getD P.start.top)
    let l' : List (Fin (cachedMachine P).symbols) :=
      annotateCells (cacheCellCode P) l c.tail.head?
    have ht : (cachedMachine P).table (cachedConfig P c).state
        (cachedConfig P c).top (some b) = some (q',l') := by
      change cacheTable P (cacheStateCode P (c.state,c.top))
        (cacheCellCode P (c.top,c.tail.head?)) (some b) = some (q',l')
      simp only [cacheTable, Equiv.symm_apply_apply, h, Option.map_some, q', l']
      rfl
    cases hs : l ++ c.tail with
    | nil =>
      have hl : l' ++ (cachedConfig P c).tail = [] :=
        (cachedStack_append P c l).trans
          (congrArg (fun s => annotateCells (cacheCellCode P) s none) hs)
      have hx := cachedAdvance_of_nil (cachedMachine P) (cachedConfig P c) b q' l' ht hl
      have hy := cachedAdvance_of_nil P c b q l h hs
      exact hx.trans ((congrArg (Option.map (cachedConfig P)) hy).symm)
    | cons a u =>
      let d : P.Config := ⟨q,a,u⟩
      let D := cachedConfig P d
      have hhead := cachedHead_of_append_cons l c.tail a u hs
      have hstate : q' = D.state :=
        congrArg (fun s : Option (Fin P.symbols) =>
          cacheStateCode P (q, s.getD P.start.top)) hhead
      have hl : l' ++ (cachedConfig P c).tail = D.top :: D.tail := by
        calc
          _ = annotateCells (cacheCellCode P) (l ++ c.tail) none :=
            cachedStack_append P c l
          _ = annotateCells (cacheCellCode P) (a :: u) none :=
            congrArg (fun s => annotateCells (cacheCellCode P) s none) hs
          _ = _ := by
            change cacheCellCode P (a,u.head?.or none) ::
              annotateCells (cacheCellCode P) u none =
              cacheCellCode P (a,u.head?) :: annotateCells (cacheCellCode P) u none
            cases u <;> rfl
      have hx := cachedAdvance_of_cons (cachedMachine P) (cachedConfig P c)
        b q' l' D.top D.tail ht hl
      have hy : P.control.advance c (some b) = some d :=
        cachedAdvance_of_cons P c b q l a u h hs
      have he : (⟨q', D.top, D.tail⟩ : (cachedMachine P).Config) = D :=
        congrArg (fun p => (⟨p,D.top,D.tail⟩ : (cachedMachine P).Config)) hstate
      exact hx.trans ((congrArg some he).trans
        ((congrArg (Option.map (cachedConfig P)) hy).symm))

/-- The encoded run agrees with the source run for any word and starting
configuration. -/
theorem cachedMachine_readWord (P : Agafonov.Algthermo.Storage.Pushdown) (w : Word) (c : P.Config) :
    readWord (cachedMachine P).control (cachedConfig P c) w =
      (readWord P.control c w).map (cachedConfig P) := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih =>
    simp only [readWord, cachedMachine_advance]
    cases P.control.advance c (some b) with
    | none => rfl
    | some d => exact ih d

/-- Final-state acceptance in the compiled machine inspects only the source
control and the cached symbol. -/
def cachedAccept (P : PushdownSelector) : Fin (cachedMachine P.toPushdown).states → Bool :=
  fun q => let s := (cacheStateCode P.toPushdown).symm q; P.keep s.1 s.2

theorem cachedAccept_config (P : PushdownSelector) (c : P.toPushdown.Config) :
    cachedAccept P (cachedConfig P.toPushdown c).state = P.keep c.state c.top := by
  simp only [cachedAccept, cachedConfig, Equiv.symm_apply_apply]

/-- The observation language of a one-cell, real-time early selector is
accepted by a one-cell, real-time pushdown by final state. This equivalence
holds even on words on which the source run is undefined. -/
theorem realtimeSelector_acceptedLanguage (P : PushdownSelector)
    (ht : P.timing = .early) (hi : P.start.tail = [])
    (hs : ∀ q a, P.table q a none = none) :
    ∃ (M : Agafonov.Algthermo.Storage.Pushdown) (accept : Fin M.states → Bool),
      M.start.tail = [] ∧ (∀ q a, M.table q a none = none) ∧
      ∀ w : Word, P.decision w = true ↔ w ∈ acceptedLanguage M accept := by
  refine ⟨cachedMachine P.toPushdown, cachedAccept P, rfl, fun _ _ => rfl, ?_⟩
  intro w
  have hP (c : P.toPushdown.Config) : P.toPushdown.control.silent c = false := by
    change (P.table c.state c.top none).isSome = false
    rw [hs]
    rfl
  have hM (c : (cachedMachine P.toPushdown).Config) :
      (cachedMachine P.toPushdown).control.silent c = false := rfl
  change P.decision w = true ↔
    ∃ c : (cachedMachine P.toPushdown).Config,
      (cachedMachine P.toPushdown).control.snapshot .early w w.length = some c ∧
      cachedAccept P c.state = true
  rw [PushdownSelector.decision, ht, realtime_snapshot_eq_readWord _ hP,
    realtime_snapshot_eq_readWord _ hM]
  change _ ↔ ∃ c : (cachedMachine P.toPushdown).Config,
    readWord (cachedMachine P.toPushdown).control (cachedMachine P.toPushdown).start w =
      some c ∧ cachedAccept P c.state = true
  rw [cachedMachine_initial _ hi, cachedMachine_readWord]
  change ((readWord P.toPushdown.control P.start w).map
    (fun c => P.keep c.state c.top)).getD false = true ↔ _
  cases readWord P.toPushdown.control P.start w with
  | none => simp
  | some c => simp [cachedAccept_config]

/-- Every decision of the reflected-macro selector is a deterministic
context-free final-state test, including prefixes ending inside a macro. -/
theorem macroSelector_acceptedLanguage :
    ∃ (M : Agafonov.Algthermo.Storage.Pushdown) (accept : Fin M.states → Bool),
      M.start.tail = [] ∧ (∀ q a, M.table q a none = none) ∧
      ∀ w : Word, macroSelector.decision w = true ↔ w ∈ acceptedLanguage M accept :=
  realtimeSelector_acceptedLanguage macroSelector macroSelector_contract.1
    macroSelector_contract.2.1 macroSelector_contract.2.2.1

end
end Agafonov.Closing.Pushdown
