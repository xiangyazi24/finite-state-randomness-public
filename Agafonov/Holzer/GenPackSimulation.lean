import Agafonov.Holzer.GenPackValidator

namespace Agafonov.Holzer

open scoped Classical

noncomputable section

local instance holzerPackTapeInstance (α : Type) [Fintype α] :
    Fintype (HolzerTapeSym α) :=
  holzerPackTapeFintype α

/-- Holzer, Lemma 20: query the first component of base cell i+1
in place of the original input variable i. The default letter is
never used on a valid interior cell. Preserve splits and relays. -/
def holzerPackSimNode {α : Type} {n k b : ℕ}
    (a : α) (hk : 0 < k) :
    HolzerGenNode α n b →
      HolzerPackLayerNode (HolzerTupleAlphabet α k) ((n + 2) ^ k)
        (HolzerPackState α b)
  | .query i f =>
      .query (holzerPackBase hk (holzerPackInterior i))
        (fun v => holzerPackActive (f (holzerPackUnmark a (v (holzerPackFirst hk)))))
  | .split l r => .split (holzerPackActive l) (holzerPackActive r)
  | .relay r => .relay (holzerPackActive r)

theorem holzerPackSimStep {α : Type} {n k b : ℕ}
    (a : α) (hk : 0 < k)
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k)
    (v : HolzerGenNode α n b) (r : HolzerPackState α b) :
    holzerPackLayerStep x (holzerPackSimNode a hk v) r ↔
      ∃ u : Fin b, r = holzerPackActive u ∧
        HolzerGenBranchStep (holzerPackData a hk x) v u := by
  cases v with
  | query i f =>
      change r = holzerPackActive (f (holzerPackData a hk x i)) ↔
        ∃ u, r = holzerPackActive u ∧ u = f (holzerPackData a hk x i)
      constructor
      · intro h
        exact ⟨_, h, rfl⟩
      · rintro ⟨u, hu, he⟩
        exact hu.trans (congrArg holzerPackActive he)
  | split l u =>
      change (r = holzerPackActive l ∨ r = holzerPackActive u) ↔
        ∃ s, r = holzerPackActive s ∧ (s = l ∨ s = u)
      constructor
      · rintro (h | h)
        · exact ⟨l, h, Or.inl rfl⟩
        · exact ⟨u, h, Or.inr rfl⟩
      · rintro ⟨s, hs, h | h⟩
        · exact Or.inl (hs.trans (congrArg holzerPackActive h))
        · exact Or.inr (hs.trans (congrArg holzerPackActive h))
  | relay u =>
      change r = holzerPackActive u ↔
        ∃ s, r = holzerPackActive s ∧ s = u
      constructor
      · intro h
        exact ⟨u, h, rfl⟩
      · rintro ⟨s, hs, he⟩
        exact hs.trans (congrArg holzerPackActive he)

def holzerPackSimLayer {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n) (t : Fin B.depth) :
    HolzerPackLayer (HolzerTupleAlphabet α k) ((n + 2) ^ k)
      (HolzerPackState α B.width)
  | some (.inr u) => holzerPackSimNode a hk (B.nodes t u)
  | _ => .relay none

def holzerPackSimLayers {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n) :
    List (HolzerPackLayer (HolzerTupleAlphabet α k) ((n + 2) ^ k)
      (HolzerPackState α B.width)) :=
  List.ofFn (holzerPackSimLayer a hk B)

theorem holzerPackSimLayers_length {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n) :
    (holzerPackSimLayers a hk B).length = B.depth :=
  List.length_ofFn

/-- Exactly t simulated layers have precisely the original reachability
relation, with the slot embedded in the disjoint active summand. -/
theorem holzerPackSimPrefix {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n)
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k)
    (t : ℕ) (ht : t ≤ B.depth) (r : HolzerPackState α B.width) :
    holzerPackPath x ((holzerPackSimLayers a hk B).take t)
      (holzerPackActive B.start) r ↔
      ∃ u : Fin B.width, r = holzerPackActive u ∧
        HolzerGenBPReach B (holzerPackData a hk x) t u := by
  induction t generalizing r with
  | zero =>
      change r = holzerPackActive B.start ↔
        ∃ u, r = holzerPackActive u ∧ u = B.start
      constructor
      · intro h
        exact ⟨B.start, h, rfl⟩
      · rintro ⟨u, hu, he⟩
        exact hu.trans (congrArg holzerPackActive he)
  | succ t ih =>
      have htlt : t < B.depth := by omega
      have hlt : t < (holzerPackSimLayers a hk B).length := by
        rwa [holzerPackSimLayers_length]
      rw [List.take_succ_eq_append_getElem hlt, holzerPackPath_append]
      have hf : (holzerPackSimLayers a hk B)[t]'hlt =
          holzerPackSimLayer a hk B ⟨t, htlt⟩ := by
        simp [holzerPackSimLayers]
      rw [hf]
      constructor
      · rintro ⟨v, hv, he⟩
        obtain ⟨u, rfl, hu⟩ := (ih (by omega) v).mp hv
        have he' := (holzerPackPath_one x _ _ _).mp he
        change holzerPackLayerStep x
          (holzerPackSimNode a hk (B.nodes ⟨t, htlt⟩ u)) r at he'
        obtain ⟨w, hw, hs⟩ := (holzerPackSimStep a hk x _ r).mp he'
        exact ⟨w, hw, htlt, u, hu, hs⟩
      · rintro ⟨w, hw, h, u, hu, hs⟩
        refine ⟨holzerPackActive u, (ih (by omega) _).mpr ⟨u, rfl, hu⟩, ?_⟩
        apply (holzerPackPath_one x _ _ _).mpr
        change holzerPackLayerStep x
          (holzerPackSimNode a hk (B.nodes ⟨t, h⟩ u)) r
        exact (holzerPackSimStep a hk x _ r).mpr ⟨w, hw, hs⟩

theorem holzerPackSimPath {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n)
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k)
    (r : HolzerPackState α B.width) :
    holzerPackPath x (holzerPackSimLayers a hk B)
      (holzerPackActive B.start) r ↔
      ∃ u : Fin B.width, r = holzerPackActive u ∧
        HolzerGenBPReach B (holzerPackData a hk x) B.depth u := by
  have h := holzerPackSimPrefix a hk B x B.depth le_rfl r
  have ht : (holzerPackSimLayers a hk B).take B.depth =
      holzerPackSimLayers a hk B := by
    rw [← holzerPackSimLayers_length a hk B, List.take_length]
  rw [ht] at h
  exact h

theorem holzerPackSimPath_none {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n)
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k)
    (r : HolzerPackState α B.width) :
    holzerPackPath x (holzerPackSimLayers a hk B) none r ↔ r = none := by
  apply holzerPackPath_relay
  intro f hf
  unfold holzerPackSimLayers at hf
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hf
  rfl

theorem holzerPackSimLayers_det {α : Type} {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n)
    (hd : HolzerGenBPDeterministic B) :
    ∀ f ∈ holzerPackSimLayers a hk B, ∀ s, holzerPackLayerDet (f s) := by
  intro f hf s
  unfold holzerPackSimLayers at hf
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hf
  cases s with
  | none => trivial
  | some s =>
      cases s with
      | inl m => trivial
      | inr u =>
          have h := hd t u
          change holzerPackLayerDet (holzerPackSimNode a hk (B.nodes t u))
          generalize B.nodes t u = v at h ⊢
          cases v with
          | query i f => trivial
          | split l r => exact h
          | relay r => trivial

def holzerPackEnter {α : Type} {N k b : ℕ} (u : Fin b) :
    HolzerPackLayer (HolzerTupleAlphabet α k) N (HolzerPackState α b)
  | some (.inl _) => .relay (holzerPackActive u)
  | _ => .relay none

/-- The validator and source simulation use disjoint summands of the
same finite slot type. There is no multiplicative validator overhead. -/
def holzerPackProgram {α : Type} [Fintype α] {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n) :
    HolzerGenProgram (HolzerTupleAlphabet α k) ((n + 2) ^ k) :=
  holzerPackNumberProgram
    (holzerPackTestLayers (holzerPackChecks n hk) ++
      ([holzerPackEnter B.start] ++ holzerPackSimLayers a hk B))
    holzerPackReady (fun s => ∃ u : Fin B.width, s = holzerPackActive u ∧ u ∈ B.final)

theorem holzerPackProgram_width {α : Type} [Fintype α] {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n) :
    (holzerPackProgram a hk B).width =
      Fintype.card (HolzerTapeSym α) + B.width + 1 := by
  change Fintype.card (HolzerPackState α B.width) = _
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]

theorem holzerPackProgram_depth {α : Type} [Fintype α] {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n) :
    (holzerPackProgram a hk B).depth =
      2 * (n + 2 + (n + 2) ^ k * k) + 1 + B.depth := by
  change (holzerPackTestLayers (b := B.width) (holzerPackChecks (α := α) n hk) ++
    ([holzerPackEnter B.start] ++ holzerPackSimLayers a hk B)).length = _
  simp only [List.length_append, List.length_cons, List.length_nil,
    holzerPackTestLayers_length, holzerPackChecks_length, holzerPackSimLayers_length]
  omega

theorem holzerPackProgram_det {α : Type} [Fintype α] {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n)
    (hd : HolzerGenBPDeterministic B) :
    HolzerGenBPDeterministic (holzerPackProgram a hk B) := by
  unfold holzerPackProgram
  apply holzerPackNumberProgram_det
  intro f hf s
  rcases List.mem_append.mp hf with hf | hf
  · exact holzerPackTestLayers_det _ f hf s
  · rcases List.mem_append.mp hf with hf | hf
    · have he : f = holzerPackEnter B.start := List.mem_singleton.mp hf
      subst f
      cases s with
      | none => trivial
      | some s => cases s <;> trivial
    · exact holzerPackSimLayers_det a hk B hd f hf s

/-- Acceptance requires both a valid complete tuple word and acceptance
of its decoded original assignment. The sink never enters simulation. -/
theorem holzerPackProgram_accepts {α : Type} [Fintype α] {n k : ℕ}
    (a : α) (hk : 0 < k) (B : HolzerGenProgram α n)
    (x : Fin ((n + 2) ^ k) → HolzerTupleAlphabet α k) :
    HolzerGenBPAccepts (holzerPackProgram a hk B) x ↔
      HolzerPackFormat hk x ∧ HolzerGenBPAccepts B (holzerPackData a hk x) := by
  unfold holzerPackProgram
  rw [holzerPackNumberProgram_accepts]
  constructor
  · rintro ⟨r, hp, hF⟩
    rw [holzerPackPath_append] at hp
    obtain ⟨v, hv, hp⟩ := hp
    rw [holzerPackPath_append] at hp
    obtain ⟨z, hz, hr⟩ := hp
    have hv' := (holzerPackTestLayers_ready x (holzerPackChecks n hk) v).mp hv
    by_cases hf : HolzerPackFormat hk x
    · have hall := (holzerPackChecks_format hk x).mpr hf
      rw [if_pos hall] at hv'
      subst v
      have hz' := (holzerPackPath_one x _ _ _).mp hz
      change z = holzerPackActive B.start at hz'
      subst z
      obtain ⟨u, hu, hs⟩ := (holzerPackSimPath a hk B x r).mp hr
      obtain ⟨w, hw, hmem⟩ := hF
      have he : u = w := by
        have h := hu.symm.trans hw
        simpa [holzerPackActive] using h
      subst w
      exact ⟨hf, u, hs, hmem⟩
    · have hall : ¬ ∀ c ∈ holzerPackChecks n hk, holzerPackCheckPass x c :=
        fun h => hf ((holzerPackChecks_format hk x).mp h)
      rw [if_neg hall] at hv'
      subst v
      have hz' := (holzerPackPath_one x _ _ _).mp hz
      change z = none at hz'
      subst z
      have hr' := (holzerPackSimPath_none a hk B x r).mp hr
      subst r
      obtain ⟨w, hw, _⟩ := hF
      cases hw
  · rintro ⟨hf, u, hu, hmem⟩
    refine ⟨holzerPackActive u, ?_, u, rfl, hmem⟩
    rw [holzerPackPath_append]
    refine ⟨holzerPackReady, ?_, ?_⟩
    · apply (holzerPackTestLayers_ready x (holzerPackChecks n hk) _).mpr
      rw [if_pos ((holzerPackChecks_format hk x).mpr hf)]
    · rw [holzerPackPath_append]
      refine ⟨holzerPackActive B.start, ?_, ?_⟩
      · exact (holzerPackPath_one x _ _ _).mpr rfl
      · exact (holzerPackSimPath a hk B x _).mpr ⟨u, rfl, hu⟩

#print axioms holzerPackSimStep
#print axioms holzerPackSimLayers_length
#print axioms holzerPackSimPrefix
#print axioms holzerPackSimPath
#print axioms holzerPackSimPath_none
#print axioms holzerPackSimLayers_det
#print axioms holzerPackProgram_width
#print axioms holzerPackProgram_depth
#print axioms holzerPackProgram_det
#print axioms holzerPackProgram_accepts

end

end Agafonov.Holzer
