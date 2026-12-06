module
public import Agafonov.Holzer.GenPackLayers
public import Mathlib.Data.Fintype.Prod
@[expose] public section

/-!
# Fixed-length binary queries in layered branching programs

Holzer (2002), Theorem 22. A letter query is expanded into a scan of
its one-hot block. During the scan a slot stores either the source
of the query or its already determined successor.
-/

namespace Agafonov.Closing.Holzer

open Agafonov.Holzer

noncomputable section

/-- Decode a one-hot block by taking its first true bit, with a default
for the all-zero block (Holzer, Theorem 22). -/
def firstTrue {m : ℕ} (fallback : Fin m) (read : Fin m → Bool) : Fin m :=
  ((List.finRange m).find? read).getD fallback

abbrev Slot (b : ℕ) := Bool × Fin b

def scanLayer {α : Type} {n m N b : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α)
    (node : Fin b → HolzerGenNode α n b) (j : Fin m) :
    HolzerPackLayer Bool N (Slot b) := fun (done, s) =>
  if done then .relay (true, s)
  else
    match node s with
    | .query i f => .query (addr i j) (fun v => if v then (true, f (letter j)) else (false, s))
    | _ => .relay (false, s)

def finishLayer {α : Type} {n b N : ℕ} (fallback : α)
    (node : Fin b → HolzerGenNode α n b) : HolzerPackLayer Bool N (Slot b) :=
  fun (done, s) =>
    if done then .relay (false, s)
    else
      match node s with
      | .query _ f => .relay (false, f fallback)
      | .split l r => .split (false, l) (false, r)
      | .relay r => .relay (false, r)

private def scanResult {α : Type} {n m N b : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α)
    (node : Fin b → HolzerGenNode α n b) (x : Fin N → Bool)
    (js : List (Fin m)) (s : Fin b) : Slot b :=
  match node s with
  | .query i f =>
    match js.find? (fun j => x (addr i j)) with
    | some j => (true, f (letter j))
    | none => (false, s)
  | _ => (false, s)

private theorem scan_path {α : Type} {n m N b : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α)
    (node : Fin b → HolzerGenNode α n b) (x : Fin N → Bool)
    (js : List (Fin m)) (s : Fin b) (r : Slot b) :
    holzerPackPath x (js.map (scanLayer addr letter node)) (false, s) r ↔
      r = scanResult addr letter node x js s := by
  induction js with
  | nil => cases h : node s <;> simp [holzerPackPath, scanResult, h]
  | cons j js ih =>
    change (∃ u, holzerPackLayerStep x (scanLayer addr letter node j (false, s)) u ∧
      holzerPackPath x (js.map (scanLayer addr letter node)) u r) ↔ _
    cases h : node s with
    | query i f =>
      cases hx : x (addr i j) with
      | false =>
        simpa [scanLayer, scanResult, holzerPackLayerStep, List.find?_cons, h, hx] using ih
      | true =>
        have hs := holzerPackPath_relay x (js.map (scanLayer addr letter node))
          (true, f (letter j)) r (by
            intro g hg
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp hg
            rfl)
        simpa [scanLayer, scanResult, holzerPackLayerStep, List.find?_cons, h, hx] using hs
    | split l u =>
      simpa [scanLayer, scanResult, holzerPackLayerStep, h] using ih
    | relay u =>
      simpa [scanLayer, scanResult, holzerPackLayerStep, h] using ih

def blockLayers {α : Type} {n m N b : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α) (fallback : Fin m)
    (node : Fin b → HolzerGenNode α n b) : List (HolzerPackLayer Bool N (Slot b)) :=
  (List.finRange m).map (scanLayer addr letter node) ++ [finishLayer (letter fallback) node]

private theorem block_path {α : Type} {n m N b : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α) (fallback : Fin m)
    (node : Fin b → HolzerGenNode α n b) (x : Fin N → Bool) (s : Fin b) (r : Slot b) :
    holzerPackPath x (blockLayers addr letter fallback node) (false, s) r ↔
      r.1 = false ∧ HolzerGenBranchStep
        (fun i => letter (firstTrue fallback (fun j => x (addr i j)))) (node s) r.2 := by
  rw [blockLayers, holzerPackPath_append]
  simp only [scan_path, holzerPackPath_one]
  rcases r with ⟨done, r⟩
  cases h : node s with
  | query i f =>
    cases hv : (List.finRange m).find? (fun j => x (addr i j)) <;>
      simp [scanResult, h, hv, finishLayer, firstTrue, holzerPackLayerStep,
        HolzerGenBranchStep]
  | split l u =>
    simp [scanResult, h, finishLayer, holzerPackLayerStep,
      HolzerGenBranchStep, Prod.mk.injEq, and_or_left]
  | relay u =>
    simp [scanResult, h, finishLayer, holzerPackLayerStep,
      HolzerGenBranchStep, Prod.mk.injEq]

def blocks {α : Type} {n m N : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α) (fallback : Fin m)
    (B : HolzerGenProgram α n) : List (HolzerPackLayer Bool N (Slot B.width)) :=
  ((List.finRange B.depth).map B.nodes).flatMap (blockLayers addr letter fallback)

/-- The program obtained by expanding each letter query to fixed
binary addresses (Holzer, Theorem 22). -/
def blockQueryProgram {α : Type} {n m N : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α) (fallback : Fin m)
    (B : HolzerGenProgram α n) : HolzerGenProgram Bool N :=
  holzerPackNumberProgram (blocks addr letter fallback B) (false, B.start)
    (fun q => q.1 = false ∧ q.2 ∈ B.final)

/-- The expansion uses two slots per source slot (Holzer, Theorem 22). -/
theorem blockQueryProgram_width {α : Type} {n m N : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α) (fallback : Fin m)
    (B : HolzerGenProgram α n) :
    (blockQueryProgram addr letter fallback B).width = 2 * B.width := by
  change Fintype.card (Slot B.width) = _
  rw [Fintype.card_prod, Fintype.card_fin]
  rfl

private theorem blocks_length {α : Type} {n m N b : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α) (fallback : Fin m)
    (ns : List (Fin b → HolzerGenNode α n b)) :
    (ns.flatMap (blockLayers addr letter fallback)).length = ns.length * (m + 1) := by
  induction ns with
  | nil => simp
  | cons f fs ih =>
    simp [List.flatMap_cons, blockLayers, ih, Nat.add_mul, Nat.add_comm, Nat.add_assoc]

/-- The expansion takes m queries and one finishing layer per
original layer (Holzer, Theorem 22). -/
theorem blockQueryProgram_depth {α : Type} {n m N : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α) (fallback : Fin m)
    (B : HolzerGenProgram α n) :
    (blockQueryProgram addr letter fallback B).depth = B.depth * (m + 1) := by
  change (blocks addr letter fallback B).length = _
  unfold blocks
  rw [blocks_length]
  simp

/-- Expansion adds no splits to a deterministic program (Holzer, Theorem 22). -/
theorem blockQueryProgram_det {α : Type} {n m N : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α) (fallback : Fin m)
    (B : HolzerGenProgram α n) (hdet : HolzerGenBPDeterministic B) :
    HolzerGenBPDeterministic (blockQueryProgram addr letter fallback B) := by
  apply holzerPackNumberProgram_det
  intro f hf s
  obtain ⟨node, hn, ht⟩ := List.mem_flatMap.mp hf
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hn
  rcases List.mem_append.mp ht with hm | hm
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    rcases s with ⟨done, s⟩
    cases done <;> cases h : B.nodes t s <;> simp [scanLayer, h, holzerPackLayerDet]
  · obtain rfl := List.mem_singleton.mp hm
    rcases s with ⟨done, s⟩
    have hs := hdet t s
    cases done <;> cases h : B.nodes t s <;>
      simp_all [finishLayer, holzerPackLayerDet]

private theorem blocks_path {α : Type} {n m N b : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α) (fallback : Fin m)
    (x : Fin N → Bool) (fs : List (Fin b → HolzerGenNode α n b))
    (s r : Fin b) :
    holzerPackPath x (fs.flatMap (blockLayers addr letter fallback)) (false, s) (false, r) ↔
      holzerPackPath
        (fun i => letter (firstTrue fallback (fun j => x (addr i j))))
        (fs.map (fun f t => match f t with
          | .query i next => .query i next
          | .split l u => .split l u
          | .relay u => .relay u)) s r := by
  induction fs generalizing s with
  | nil => simp [holzerPackPath]
  | cons f fs ih =>
    rw [List.flatMap_cons, holzerPackPath_append]
    simp only [block_path]
    change (∃ u : Slot b, (u.1 = false ∧ _) ∧ _) ↔ ∃ t : Fin b, _ ∧ _
    constructor
    · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, hr⟩
      change a = false at ha
      subst a
      refine ⟨t, ?_, (ih t).mp hr⟩
      cases h : f s <;> simpa [h, holzerPackLayerStep, HolzerGenBranchStep] using ht
    · rintro ⟨t, ht, hr⟩
      refine ⟨(false, t), ⟨rfl, ?_⟩, (ih t).mpr hr⟩
      cases h : f s <;> simpa [h, holzerPackLayerStep, HolzerGenBranchStep] using ht

private def viewLayer {α : Type} {n b : ℕ} (node : Fin b → HolzerGenNode α n b) :
    HolzerPackLayer α n (Fin b) := fun s =>
  match node s with
  | .query i f => .query i f
  | .split l r => .split l r
  | .relay r => .relay r

private theorem view_reach {α : Type} {n : ℕ} (B : HolzerGenProgram α n)
    (x : Fin n → α) (t : ℕ) (ht : t ≤ B.depth) (r : Fin B.width) :
    holzerPackPath x (((List.finRange B.depth).map (fun u => viewLayer (B.nodes u))).take t)
      B.start r ↔ HolzerGenBPReach B x t r := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    have hl : t < ((List.finRange B.depth).map (fun u => viewLayer (B.nodes u))).length := by
      simpa using (show t < B.depth by omega)
    rw [List.take_succ_eq_append_getElem hl, holzerPackPath_append]
    have hn : ((List.finRange B.depth).map (fun u => viewLayer (B.nodes u)))[t] =
        viewLayer (B.nodes ⟨t, by omega⟩) := by simp
    rw [hn]
    simp only [ih (Nat.le_of_succ_le ht), holzerPackPath_one]
    have hs (s : Fin B.width) : holzerPackLayerStep x (viewLayer (B.nodes ⟨t, by omega⟩) s) r ↔
        HolzerGenBranchStep x (B.nodes ⟨t, by omega⟩ s) r := by
      unfold viewLayer
      cases B.nodes ⟨t, by omega⟩ s <;> rfl
    simp only [hs, HolzerGenBPReach]
    exact ⟨fun ⟨s, hr, hs⟩ => ⟨by omega, s, hr, hs⟩,
      fun ⟨_, s, hr, hs⟩ => ⟨s, hr, hs⟩⟩

/-- The expanded program accepts exactly the input decoded by its
fixed blocks (Holzer, Theorem 22). -/
theorem blockQueryProgram_accepts {α : Type} {n m N : ℕ}
    (addr : Fin n → Fin m → Fin N) (letter : Fin m → α) (fallback : Fin m)
    (B : HolzerGenProgram α n) (x : Fin N → Bool) :
    HolzerGenBPAccepts (blockQueryProgram addr letter fallback B) x ↔
      HolzerGenBPAccepts B (fun i => letter (firstTrue fallback (fun j => x (addr i j)))) := by
  rw [blockQueryProgram, holzerPackNumberProgram_accepts]
  let y := fun i => letter (firstTrue fallback (fun j => x (addr i j)))
  have h (r : Fin B.width) :
      holzerPackPath x (blocks addr letter fallback B) (false, B.start) (false, r) ↔
        HolzerGenBPReach B y B.depth r := by
    change holzerPackPath x (((List.finRange B.depth).map B.nodes).flatMap
      (blockLayers addr letter fallback)) (false, B.start) (false, r) ↔ _
    rw [blocks_path, List.map_map]
    have hr := view_reach B y B.depth le_rfl r
    rw [List.take_of_length_le (by simp)] at hr
    exact hr
  constructor
  · rintro ⟨⟨done, r⟩, hp, hd, hf⟩
    change done = false at hd
    subst done
    exact ⟨r, (h r).mp hp, hf⟩
  · rintro ⟨r, hr, hf⟩
    exact ⟨(false, r), (h r).mpr hr, rfl, hf⟩


end

end Agafonov.Closing.Holzer
