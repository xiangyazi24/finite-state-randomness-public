module
public import Agafonov.Algthermo.Heads.SelectorClockMacroBlock
public import Agafonov.Algthermo.Heads.SelectorPairedHistoryProduct
@[expose] public section

/-!
# Decomposition of completed paired clock histories into rank blocks

The physical clocks in *Selection-based multi-head Kamae–Weiss*
(§3.14.10) are cut at deterministic common ranks. A completed
finite-horizon history determines full marked blocks followed by
one residual marked block. The physical cap applies separately to
each block.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory
open scoped Classical ENNReal

/-- The two physical words belonging to one synchronized rank block. -/
abbrev SelectorClockWords := List (Fin 2 × Fin 2) × List (Fin 2 × Fin 2)

/-- The underlying pair of free physical controls. -/
abbrev SelectorClockControls (q : ℕ) := (Fin q × Fin 2) × (Fin q × Fin 2)

/-- Reading the pair of physical words reaches the next physical controls. -/
def selectorClockControlsNext {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (w : SelectorClockWords) : SelectorClockControls q :=
  ((selectorFreeReadState R s.1 false w.1).vertex,(selectorFreeReadState R s.2 true w.2).vertex)

/-- Both block histories terminate at the same common rank and within the cap. -/
def selectorClockWordsValid {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : SelectorClockControls q) (k H : ℕ) (w : SelectorClockWords) : Prop :=
  w.1.length ≤ H ∧ w.2.length ≤ H ∧
    selectorClockBoundary R s.1 false k w.1 ∧ selectorClockBoundary R s.2 true k w.2

/-- The prescribed transcript has `N` full blocks and one terminal block. -/
def selectorClockTraceValid {q : ℕ} (R : SelectionRule 2 1 (Fin q)) (B r H : ℕ) :
    ℕ → SelectorClockControls q → List SelectorClockWords → Prop
  | 0,s,[w] => selectorClockWordsValid R s r H w
  | n+1,s,w::ws => selectorClockWordsValid R s B H w ∧
      selectorClockTraceValid R B r H n (selectorClockControlsNext R s w) ws
  | _,_,_ => False

/-- Concatenating the physical words of all successive blocks on each side. -/
def selectorClockTraceJoin : List SelectorClockWords → SelectorClockWords
  | [] => ([],[])
  | w::ws => (w.1++(selectorClockTraceJoin ws).1,w.2++(selectorClockTraceJoin ws).2)

/-- Every completed common-rank history with a physical horizon bound
has a block transcript with the same concatenated physical words. -/
theorem selectorClockTrace_exists {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (B r H N : ℕ) (s : SelectorClockControls q) (w : SelectorClockWords)
    (hw : selectorClockWordsValid R s (N*B+r) H w) :
    ∃ ws, selectorClockTraceValid R B r H N s ws ∧ selectorClockTraceJoin ws = w := by
  induction N generalizing s w with
  | zero =>
      refine ⟨[w],?_,?_⟩
      · simpa only [selectorClockTraceValid,Nat.zero_mul,Nat.zero_add] using hw
      · cases w; simp [selectorClockTraceJoin]
  | succ n ih =>
      have hn : (n+1)*B+r = B+(n*B+r) := by rw [Nat.add_mul,Nat.one_mul]; omega
      obtain ⟨u,a,he,hu,ha⟩ := selectorClockBoundary_split R s.1 false B (n*B+r) w.1 (hn ▸ hw.2.2.1)
      obtain ⟨v,b,hf,hv,hb⟩ := selectorClockBoundary_split R s.2 true B (n*B+r) w.2 (hn ▸ hw.2.2.2)
      have h₀ := hw.1
      have h₁ := hw.2.1
      rw [he,List.length_append] at h₀
      rw [hf,List.length_append] at h₁
      obtain ⟨ws,hws,hjoin⟩ := ih (selectorClockControlsNext R s (u,v)) (a,b)
        ⟨by change a.length ≤ H; omega,by change b.length ≤ H; omega,ha,hb⟩
      refine ⟨(u,v)::ws,⟨⟨by change u.length ≤ H; omega,by change v.length ≤ H; omega,hu,hv⟩,hws⟩,?_⟩
      apply Prod.ext
      · change u++(selectorClockTraceJoin ws).1 = w.1
        rw [hjoin,he]
      · change v++(selectorClockTraceJoin ws).2 = w.2
        rw [hjoin,hf]

/-- The displacement of a transcript is the difference between its
total front and source physical durations. -/
theorem selectorClockTraceJoin_duration (ws : List SelectorClockWords) :
    ((selectorClockTraceJoin ws).2.length : ℤ)-(selectorClockTraceJoin ws).1.length =
      (ws.map (fun w => (w.2.length : ℤ)-w.1.length)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [selectorClockTraceJoin,List.length_append,Nat.cast_add,List.map_cons,List.sum_cons]
      omega

end Agafonov.Algthermo.Heads
