import Agafonov.Holzer.Machine
import Mathlib.Data.List.Basic

/-!
# Serialized layered accessibility

Holzer (2002), Lemma 7.  Rows have a closing delimiter rather than an
opening delimiter.  Every bit in a row describes one potential edge;
a missing target vertex does not create an edge.
-/

namespace Agafonov.Holzer

/-- The eight block tokens for the binary layered encoding (Lemma 7). -/
inductive LayerGapToken where
  | zero
  | one
  | row
  | layer
  | last
  | accept
  | reject
  | endMark
  deriving DecidableEq

/-- The two edge tokens differ in just their last bit (Lemma 7). -/
def layerGapCode : LayerGapToken → List Bool
  | .zero => [false, false, false]
  | .one => [false, false, true]
  | .row => [false, true, false]
  | .layer => [false, true, true]
  | .last => [true, false, false]
  | .accept => [true, false, true]
  | .reject => [true, true, false]
  | .endMark => [true, true, true]

/-- Decode a complete block. A partial block is not a token (Lemma 7). -/
def layerGapDecode : Bool → Bool → Bool → LayerGapToken
  | false, false, false => .zero
  | false, false, true => .one
  | false, true, false => .row
  | false, true, true => .layer
  | true, false, false => .last
  | true, false, true => .accept
  | true, true, false => .reject
  | true, true, true => .endMark

def layerGapIndicator (b : Bool) : LayerGapToken :=
  if b then .one else .zero

def layerGapTag (b : Bool) : LayerGapToken :=
  if b then .accept else .reject

def layerGapDegreeCap (det : Bool) : ℕ :=
  if det then 1 else 2

abbrev LayerGapRow := List Bool
abbrev LayerGapLayer := List LayerGapRow

def layerGapRowTokens (r : LayerGapRow) : List LayerGapToken :=
  r.map layerGapIndicator ++ [.row]

def layerGapRowsTokens (rs : LayerGapLayer) : List LayerGapToken :=
  rs.flatMap layerGapRowTokens

def layerGapLayerTokens (rs : LayerGapLayer) : List LayerGapToken :=
  .layer :: layerGapRowsTokens rs

def layerGapTerminalTokens (ts : List Bool) : List LayerGapToken :=
  .last :: (ts.map layerGapTag ++ [.endMark])

def layerGapEncode (ts : List LayerGapToken) : List Bool :=
  ts.flatMap layerGapCode

/-- A finite layered graph with terminal accept tags (Lemma 7). -/
structure LayerGapInstance where
  layers : List LayerGapLayer
  terminal : List Bool

def LayerGapInstance.tokens (I : LayerGapInstance) : List LayerGapToken :=
  I.layers.flatMap layerGapLayerTokens ++ layerGapTerminalTokens I.terminal

def LayerGapInstance.word (I : LayerGapInstance) : List Bool :=
  layerGapEncode I.tokens

/-- Nonempty layers and the syntactic degree bound on every row.
Rows may have different lengths and may be empty (Lemma 7). -/
def LayerGapInstance.Valid (det : Bool) (I : LayerGapInstance) : Prop :=
  I.layers ≠ [] ∧ I.terminal ≠ [] ∧
    ∀ rs ∈ I.layers, rs ≠ [] ∧
      ∀ r ∈ rs, (r.filter id).length ≤ layerGapDegreeCap det

/-- Accessibility from row i. Both the indicator and the target row
must exist; the final lookup is the accepting terminal tag (Lemma 7). -/
def LayerGapReach : List LayerGapLayer → List Bool → ℕ → Prop
  | [], tags, i => tags[i]? = some true
  | rs :: rest, tags, i =>
      ∃ r : LayerGapRow, ∃ j : ℕ,
        rs[i]? = some r ∧ r[j]? = some true ∧
          LayerGapReach rest tags j

/-- The graph language on arbitrary binary words, not a promise language.
Its grammar is (Layer ((Zero|One)* Row)+)+ Last (Accept|Reject)+ End.
The only permitted words are complete valid encodings (Lemma 7). -/
def HolzerLayerGap (det : Bool) : Set (List Bool) :=
  {w | ∃ I : LayerGapInstance, I.Valid det ∧ I.word = w ∧
      LayerGapReach I.layers I.terminal 0}

theorem layerGap_code_length (t : LayerGapToken) :
    (layerGapCode t).length = 3 := by
  cases t <;> rfl

theorem layerGap_decode_code (a b c : Bool) :
    layerGapCode (layerGapDecode a b c) = [a,b,c] := by
  cases a <;> cases b <;> cases c <;> rfl

theorem layerGap_indicator_code (b : Bool) :
    layerGapCode (layerGapIndicator b) = [false,false,b] := by
  cases b <;> rfl

theorem layerGap_code_injective : Function.Injective layerGapCode := by
  intro a b
  cases a <;> cases b <;> decide

theorem layerGap_code_prefix {a b : LayerGapToken} {xs ys : List Bool}
    (h : layerGapCode a ++ xs = layerGapCode b ++ ys) :
    a = b ∧ xs = ys := by
  have he := List.append_inj h (by rw [layerGap_code_length, layerGap_code_length])
  exact ⟨layerGap_code_injective he.1, he.2⟩

theorem layerGap_encode_cons (t : LayerGapToken) (ts : List LayerGapToken) :
    layerGapEncode (t :: ts) = layerGapCode t ++ layerGapEncode ts := by
  rfl

/-- A valid accessible instance supplies a word in the language (Lemma 7). -/
theorem layerGap_encode_mem (det : Bool) (I : LayerGapInstance)
    (hv : I.Valid det) (hr : LayerGapReach I.layers I.terminal 0) :
    I.word ∈ HolzerLayerGap det :=
  ⟨I,hv,rfl,hr⟩

#print axioms layerGap_code_length
#print axioms layerGap_decode_code
#print axioms layerGap_indicator_code
#print axioms layerGap_code_injective
#print axioms layerGap_code_prefix
#print axioms layerGap_encode_cons
#print axioms layerGap_encode_mem

end Agafonov.Holzer
