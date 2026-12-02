import Agafonov.Holzer.ArbitraryDagWidth
import Agafonov.Holzer.ComplexityTheorems

/-!
# Width measured by shortest distance in a branching program

Holzer, Lemma 12 and Corollary 11. A spine supplies a short graph path to
each original node, in reverse topological order. Each path that leaves
the spine early requires opposite answers to the same input query.
The resulting graph has width at most three in shortest-distance levels.
-/

namespace Agafonov.Holzer

private inductive Slot (m : ℕ)
  | spine (i : Fin (m + 1))
  | gate (i : Fin m)
  | node (i : Fin m)

private def Slot.code {m : ℕ} : Slot m → Fin (3 * m + 1)
  | .spine i => ⟨2 * i.val, by omega⟩
  | .gate i => ⟨2 * i.val + 1, by omega⟩
  | .node i => ⟨2 * m + 1 + i.val, by omega⟩

private def Slot.decode {m : ℕ} (v : Fin (3 * m + 1)) : Slot m :=
  if h : v.val < 2 * m + 1 then
    if hz : v.val % 2 = 0 then .spine ⟨v.val / 2, by omega⟩
    else .gate ⟨v.val / 2, by omega⟩
  else .node ⟨v.val - (2 * m + 1), by omega⟩

private theorem Slot.code_decode {m : ℕ} (v : Fin (3 * m + 1)) :
    (Slot.decode v).code = v := by
  apply Fin.ext
  unfold Slot.decode
  split <;> try split
  all_goals simp only [Slot.code]
  all_goals omega

private theorem Slot.code_injective {m : ℕ} :
    Function.Injective (@Slot.code m) := by
  intro u v h
  have e := congrArg Fin.val h
  cases u <;> cases v <;> simp only [Slot.code, Fin.val_mk] at e
  all_goals first | (congr 1; apply Fin.ext; omega) | omega

private theorem Slot.code_eq {m : ℕ} (u v : Slot m) :
    u.code = v.code ↔ u = v :=
  ⟨fun h => Slot.code_injective h, congrArg Slot.code⟩

private theorem Slot.code_or {m : ℕ} (u v w : Slot m) :
    (u.code = v.code ∨ u.code = w.code) ↔ u = v ∨ u = w :=
  or_congr (Slot.code_eq u v) (Slot.code_eq u w)

private theorem Slot.decode_code {m : ℕ} (u : Slot m) : Slot.decode u.code = u :=
  Slot.code_injective (Slot.code_decode u.code)

private def Slot.distance {m : ℕ} : Slot m → ℕ
  | .spine i => i.val
  | .gate i => i.val + 1
  | .node i => m + 1 - i.val

private def Slot.kind {m : ℕ} : Slot m → Fin 3
  | .spine _ => 0
  | .gate _ => 1
  | .node _ => 2

private theorem Slot.kind_inj_at_distance {m : ℕ} {u v : Slot m}
    (hk : u.kind = v.kind) (hd : u.distance = v.distance) : u = v := by
  cases u <;> cases v <;> simp only [Slot.distance] at hd
  all_goals first
    | (congr 1; apply Fin.ext; omega)
    | (simp [Slot.kind] at hk)

private def origin {m : ℕ} : Slot m := .spine ⟨0, by omega⟩

private def nextSpine {m : ℕ} (i : Fin m) : Slot m := .spine i.succ

private def reverseNode {m : ℕ} (i : Fin m) : Slot m :=
  .node ⟨m - 1 - i.val, by omega⟩

private def nodeInstruction {n m : ℕ} :
    HolzerDagNode n m → HolzerDagNode n (3 * m + 1)
  | .query j l r => .query j (Slot.node l).code (Slot.node r).code
  | .split l r => .split (Slot.node l).code (Slot.node r).code
  | .relay v => .relay (Slot.node v).code
  | .accept => .accept
  | .reject => .reject

private def spineInstruction {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n) :
    Slot B.size → HolzerDagNode n (3 * B.size + 1)
  | .spine i =>
    if h : i.val < B.size then
      .query bit (nextSpine ⟨i.val, h⟩).code (Slot.gate ⟨i.val, h⟩).code
    else .relay (Slot.node B.start).code
  | .gate i => .query bit (reverseNode i).code (nextSpine i).code
  | .node i => nodeInstruction (B.nodes i)

private def withSpine {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n) :
    HolzerDagProgram n :=
  ⟨3 * B.size + 1, origin.code, fun v => spineInstruction B bit (Slot.decode v)⟩

private theorem withSpine_nodes_code {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (v : Slot B.size) :
    (withSpine B bit).nodes v.code = spineInstruction B bit v := by
  change spineInstruction B bit (Slot.decode v.code) = spineInstruction B bit v
  rw [Slot.decode_code]

private theorem spine_edge {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (u v : Slot B.size) :
    HolzerDagEdge (withSpine B bit) u.code v.code ↔
      match u with
      | .spine i => if h : i.val < B.size then
          v = nextSpine ⟨i.val,h⟩ ∨ v = .gate ⟨i.val,h⟩
        else v = .node B.start
      | .gate i => v = reverseNode i ∨ v = nextSpine i
      | .node i => ∃ j, HolzerDagEdge B i j ∧ v = .node j := by
  unfold HolzerDagEdge
  rw [withSpine_nodes_code]
  cases u with
  | spine i =>
    by_cases h : i.val < B.size
    · simp [spineInstruction, h]
      exact Slot.code_or v _ _
    · simp [spineInstruction, h]
      exact Slot.code_eq v _
  | gate i =>
    simp only [spineInstruction]
    exact Slot.code_or v _ _
  | node i =>
    cases h : B.nodes i <;> simp [spineInstruction, h, nodeInstruction,
      exists_eq_left, or_and_right, exists_or] <;>
      first | exact Slot.code_or v _ _ | exact Slot.code_eq v _

private theorem spine_step {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (x : Fin n → Bool) (u v : Slot B.size) :
    HolzerDagStep (withSpine B bit) x u.code v.code ↔
      match u with
      | .spine i => if h : i.val < B.size then
          v = (if x bit then .gate ⟨i.val,h⟩ else nextSpine ⟨i.val,h⟩)
        else v = .node B.start
      | .gate i => v = (if x bit then nextSpine i else reverseNode i)
      | .node i => ∃ j, HolzerDagStep B x i j ∧ v = .node j := by
  unfold HolzerDagStep
  rw [withSpine_nodes_code]
  cases u with
  | spine i =>
    by_cases h : i.val < B.size <;> cases hb : x bit <;>
      simp [spineInstruction, h, hb] <;> exact Slot.code_eq v _
  | gate i =>
    cases hb : x bit <;> simp [spineInstruction, hb] <;> exact Slot.code_eq v _
  | node i =>
    cases h : B.nodes i with
    | query j l r =>
      cases hb : x j <;> simp [spineInstruction, h, hb, nodeInstruction, exists_eq_left] <;>
        exact Slot.code_eq v _
    | split l r =>
      simp [spineInstruction, h, nodeInstruction, or_and_right, exists_or]
      exact Slot.code_or v _ _
    | relay z =>
      simp [spineInstruction, h, nodeInstruction, exists_eq_left]
      exact Slot.code_eq v _
    | accept => simp [spineInstruction, h, nodeInstruction]
    | reject => simp [spineInstruction, h, nodeInstruction]

private theorem ordered_spine {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (ho : HolzerDagOrdered B) : HolzerDagOrdered (withSpine B bit) := by
  intro u v h
  rw [← Slot.code_decode u, ← Slot.code_decode v] at h ⊢
  generalize hu : Slot.decode u = a at h ⊢
  generalize hv : Slot.decode v = b at h ⊢
  have he := (spine_edge B bit a b).mp h
  cases a with
  | spine i =>
    dsimp only at he
    split at he
    · rcases he with rfl | rfl
      · change 2 * i.val < 2 * (i.val + 1)
        omega
      · change 2 * i.val < 2 * i.val + 1
        omega
    · rw [he]
      change 2 * i.val < 2 * B.size + 1 + B.start.val
      omega
  | gate i =>
    rcases he with rfl | rfl
    · change 2 * i.val + 1 < 2 * B.size + 1 + (B.size - 1 - i.val)
      omega
    · change 2 * i.val + 1 < 2 * (i.val + 1)
      omega
  | node i =>
    obtain ⟨j, hj, rfl⟩ := he
    exact Nat.add_lt_add_left (ho i j hj) _

private theorem spine_edge_distance {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (ho : HolzerDagOrdered B) {u v : Slot B.size}
    (h : HolzerDagEdge (withSpine B bit) u.code v.code) :
    v.distance ≤ u.distance + 1 := by
  have he := (spine_edge B bit u v).mp h
  cases u with
  | spine i =>
    dsimp only at he
    split at he
    · rcases he with rfl | rfl <;> exact le_rfl
    · rename_i hi
      subst v
      change B.size + 1 - B.start.val ≤ i.val + 1
      omega
  | gate i =>
    rcases he with rfl | rfl
    · change B.size + 1 - (B.size - 1 - i.val) ≤ i.val + 1 + 1
      omega
    · exact Nat.le_succ _
  | node i =>
    obtain ⟨j, hj, rfl⟩ := he
    have hij : i.val < j.val := ho i j hj
    change B.size + 1 - j.val ≤ B.size + 1 - i.val + 1
    omega

private theorem reach_distance_le {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (ho : HolzerDagOrdered B) (t : ℕ) (v : Slot B.size)
    (h : holzerDagReachAt (withSpine B bit) t v.code) : v.distance ≤ t := by
  induction t generalizing v with
  | zero =>
    have e : v = origin := Slot.code_injective h
    subst v
    exact le_rfl
  | succ t ih =>
    obtain ⟨u, hu, huv⟩ := h
    rw [← Slot.code_decode u] at hu huv
    exact (spine_edge_distance B bit ho huv).trans (Nat.succ_le_succ (ih _ hu))

private theorem spine_reached {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (i : Fin (B.size + 1)) :
    holzerDagReachAt (withSpine B bit) i.val (Slot.spine i).code := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    refine ⟨(Slot.spine i.castSucc).code, ih, ?_⟩
    apply (spine_edge B bit _ _).mpr
    change (if h : (i.castSucc).val < B.size then
      nextSpine i = nextSpine ⟨i.castSucc.val,h⟩ ∨ nextSpine i = .gate ⟨i.castSucc.val,h⟩
      else nextSpine i = .node B.start)
    rw [dif_pos (show i.castSucc.val < B.size from i.isLt)]
    exact Or.inl rfl

private theorem reached_at_distance {n : ℕ} (B : HolzerDagProgram n)
    (bit : Fin n) (v : Slot B.size) :
    holzerDagReachAt (withSpine B bit) v.distance v.code := by
  have gate_reached (i : Fin B.size) :
      holzerDagReachAt (withSpine B bit) (i.val + 1) (Slot.gate i).code := by
    refine ⟨(Slot.spine i.castSucc).code, spine_reached B bit i.castSucc, ?_⟩
    apply (spine_edge B bit _ _).mpr
    change (if h : (i.castSucc).val < B.size then
      Slot.gate i = nextSpine ⟨i.castSucc.val,h⟩ ∨ Slot.gate i = .gate ⟨i.castSucc.val,h⟩
      else Slot.gate i = .node B.start)
    rw [dif_pos (show i.castSucc.val < B.size from i.isLt)]
    exact Or.inr rfl
  cases v with
  | spine i => exact spine_reached B bit i
  | gate i => exact gate_reached i
  | node i =>
    let j : Fin B.size := ⟨B.size - 1 - i.val, by omega⟩
    have hj : reverseNode j = Slot.node i := by
      unfold reverseNode
      congr 1
      apply Fin.ext
      change B.size - 1 - (B.size - 1 - i.val) = i.val
      omega
    have hlen : (Slot.node i).distance = (j.val + 1) + 1 := by
      change B.size + 1 - i.val = (B.size - 1 - i.val + 1) + 1
      omega
    rw [hlen]
    refine ⟨(Slot.gate j).code, gate_reached j, ?_⟩
    exact (spine_edge B bit _ _).mpr (Or.inl hj.symm)

private theorem spine_width {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (ho : HolzerDagOrdered B) (t : ℕ) :
    (holzerDagLevel (withSpine B bit) t).ncard ≤ 3 := by
  have hd (v : Fin (3 * B.size + 1)) (h : v ∈ holzerDagLevel (withSpine B bit) t) :
      (Slot.decode v).distance = t := by
    have hr := reached_at_distance B bit (Slot.decode v)
    rw [Slot.code_decode] at hr
    have hle : (Slot.decode v).distance ≤ t :=
      reach_distance_le B bit ho t _ (by
        rw [Slot.code_decode]
        exact h.1)
    exact le_antisymm hle (Nat.le_of_not_gt fun hl => h.2 _ hl hr)
  have hi : Set.InjOn (fun v => (Slot.decode v).kind)
      (holzerDagLevel (withSpine B bit) t) := by
    intro u hu v hv he
    have h := Slot.kind_inj_at_distance he ((hd u hu).trans (hd v hv).symm)
    simpa only [Slot.code_decode] using congrArg Slot.code h
  calc
    _ ≤ (Set.univ : Set (Fin 3)).ncard :=
      Set.ncard_le_ncard_of_injOn _ (fun _ _ => Set.mem_univ _) hi Set.finite_univ
    _ = 3 := by simp

private def Slot.project {n : ℕ} (B : HolzerDagProgram n) : Slot B.size → Fin B.size
  | .spine _ | .gate _ => B.start
  | .node i => i

private def Slot.enabled {n : ℕ} (B : HolzerDagProgram n) (b : Bool) :
    Slot B.size → Prop
  | .gate _ => b = true
  | .spine _ | .node _ => True

-- Reaching a gate certifies that the bit test just read true.
private theorem spine_step_sound {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (x : Fin n → Bool) (u v : Slot B.size) (hu : u.enabled B (x bit))
    (h : HolzerDagStep (withSpine B bit) x u.code v.code) :
    v.enabled B (x bit) ∧
      (u.project B = v.project B ∨ HolzerDagStep B x (u.project B) (v.project B)) := by
  have hs := (spine_step B bit x u v).mp h
  cases u with
  | spine i =>
    dsimp only at hs
    split at hs
    · cases hb : x bit <;> rw [hb] at hs <;> subst v
      · exact ⟨trivial, Or.inl rfl⟩
      · exact ⟨rfl, Or.inl rfl⟩
    · subst v
      exact ⟨trivial, Or.inl rfl⟩
  | gate i =>
    change x bit = true at hu
    change v = (if x bit then nextSpine i else reverseNode i) at hs
    rw [hu] at hs
    subst v
    exact ⟨trivial, Or.inl rfl⟩
  | node i =>
    obtain ⟨j, hij, rfl⟩ := hs
    exact ⟨trivial, Or.inr hij⟩

private theorem spine_sim_sound {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (x : Fin n → Bool) {v : Fin (3 * B.size + 1)}
    (h : Relation.ReflTransGen (HolzerDagStep (withSpine B bit) x) origin.code v) :
    (Slot.decode v).enabled B (x bit) ∧
      Relation.ReflTransGen (HolzerDagStep B x) B.start ((Slot.decode v).project B) := by
  induction h with
  | refl =>
    rw [Slot.decode_code]
    exact ⟨trivial, .refl⟩
  | @tail u v _ hs ih =>
    have hc : HolzerDagStep (withSpine B bit) x
        (Slot.decode u).code (Slot.decode v).code := by
      rw [Slot.code_decode, Slot.code_decode]
      exact hs
    obtain ⟨hv, he | he⟩ := spine_step_sound B bit x _ _ ih.1 hc
    · exact ⟨hv, he ▸ ih.2⟩
    · exact ⟨hv, ih.2.tail he⟩

private theorem actual_spine {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (x : Fin n → Bool) (i : Fin (B.size + 1)) :
    Relation.ReflTransGen (HolzerDagStep (withSpine B bit) x) origin.code
      (Slot.spine i).code := by
  induction i using Fin.induction with
  | zero => exact .refl
  | succ i ih =>
    have hs :
        HolzerDagStep (withSpine B bit) x (Slot.spine i.castSucc).code
          (if x bit then Slot.gate i else nextSpine i).code := by
      apply (spine_step B bit x _ _).mpr
      change (if h : (i.castSucc).val < B.size then
        (if x bit then Slot.gate i else nextSpine i) =
          (if x bit then Slot.gate ⟨i.castSucc.val,h⟩ else nextSpine ⟨i.castSucc.val,h⟩)
        else (if x bit then Slot.gate i else nextSpine i) = Slot.node B.start)
      have hi : i.castSucc.val < B.size := i.isLt
      rw [dif_pos hi]
      have hsame : (⟨i.castSucc.val,hi⟩ : Fin B.size) = i := Fin.ext rfl
      rw [hsame]
    cases hb : x bit
    · rw [hb] at hs
      exact ih.tail hs
    · rw [hb] at hs
      apply (ih.tail hs).tail
      apply (spine_step B bit x _ _).mpr
      change nextSpine i = (if x bit then nextSpine i else reverseNode i)
      simp only [hb, if_true]

private theorem actual_original_start {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (x : Fin n → Bool) :
    Relation.ReflTransGen (HolzerDagStep (withSpine B bit) x) origin.code
      (Slot.node B.start).code := by
  apply (actual_spine B bit x (Fin.last B.size)).tail
  apply (spine_step B bit x _ _).mpr
  change (if h : B.size < B.size then
    Slot.node B.start = (if x bit then Slot.gate ⟨B.size,h⟩ else nextSpine ⟨B.size,h⟩)
    else Slot.node B.start = Slot.node B.start)
  rw [dif_neg (Nat.lt_irrefl _)]

private theorem spine_accepts_slot {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (v : Slot B.size) :
    (withSpine B bit).nodes v.code = .accept ↔
      ∃ j, v = .node j ∧ B.nodes j = .accept := by
  change spineInstruction B bit (Slot.decode v.code) = .accept ↔ _
  rw [Slot.decode_code]
  cases v with
  | spine i =>
    by_cases h : i.val < B.size <;> simp [spineInstruction, h]
  | gate i => simp [spineInstruction]
  | node i => cases h : B.nodes i <;> simp [spineInstruction, h, nodeInstruction]

private theorem spine_accepts {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (x : Fin n → Bool) :
    HolzerDagAccepts (withSpine B bit) x ↔ HolzerDagAccepts B x := by
  constructor
  · rintro ⟨v, hv, ha⟩
    have ha' : (withSpine B bit).nodes (Slot.decode v).code = .accept := by
      rw [Slot.code_decode]
      exact ha
    obtain ⟨j, hj, hj'⟩ := (spine_accepts_slot B bit _).mp ha'
    have hs := (spine_sim_sound B bit x hv).2
    rw [hj] at hs
    exact ⟨j, hs, hj'⟩
  · rintro ⟨j, hj, ha⟩
    refine ⟨(Slot.node j).code, ?_, (spine_accepts_slot B bit _).mpr ⟨j,rfl,ha⟩⟩
    clear ha
    induction hj with
    | refl => exact actual_original_start B bit x
    | @tail u v _ hs ih =>
      exact ih.tail ((spine_step B bit x _ _).mpr ⟨v,hs,rfl⟩)

private theorem spine_det {n : ℕ} (B : HolzerDagProgram n) (bit : Fin n)
    (h : HolzerDagDeterministic B) : HolzerDagDeterministic (withSpine B bit) := by
  intro v
  have hv : (withSpine B bit).nodes v = spineInstruction B bit (Slot.decode v) := rfl
  rw [hv]
  cases Slot.decode v with
  | spine i =>
    by_cases hi : i.val < B.size <;> simp [spineInstruction, hi]
  | gate i => exact True.intro
  | node i =>
    cases e : B.nodes i <;> simp only [spineInstruction, e, nodeInstruction]
    have hi := h i
    simp only [e] at hi

private theorem depth_le_size {n : ℕ} (B : HolzerDagProgram n) (h : HolzerDagOrdered B)
    (t : ℕ) (v : Fin B.size) (hr : holzerDagReachAt B t v) : t ≤ v.val := by
  induction t generalizing v with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    obtain ⟨u, hu, huv⟩ := hr
    exact Nat.lt_of_le_of_lt (ih u hu) (h u v huv)

private noncomputable def atEmpty (L : Set (List Bool)) : HolzerDagProgram 0 := by
  classical
  exact ⟨1, 0, fun _ => if [] ∈ L then .accept else .reject⟩

private theorem atEmpty_accept (L : Set (List Bool)) (v : Fin (atEmpty L).size)
    (h : [] ∈ L) : (atEmpty L).nodes v = .accept := by
  classical
  simp only [atEmpty, if_pos h]

private theorem atEmpty_reject (L : Set (List Bool)) (v : Fin (atEmpty L).size)
    (h : [] ∉ L) : (atEmpty L).nodes v = .reject := by
  classical
  simp only [atEmpty, if_neg h]

private theorem atEmpty_ordered (L : Set (List Bool)) : HolzerDagOrdered (atEmpty L) := by
  classical
  intro u v h
  unfold HolzerDagEdge at h
  by_cases he : [] ∈ L
  · rw [atEmpty_accept L u he] at h
    exact h.elim
  · rw [atEmpty_reject L u he] at h
    exact h.elim

private theorem atEmpty_det (L : Set (List Bool)) : HolzerDagDeterministic (atEmpty L) := by
  classical
  intro v
  by_cases h : [] ∈ L
  · rw [atEmpty_accept L v h]
    exact True.intro
  · rw [atEmpty_reject L v h]
    exact True.intro

/-- Under the shortest-distance width used in Lemma 12 and Corollary 11,
every polynomial-size acyclic program family has an equivalent family
of width at most three, preserving either determinism flag. -/
theorem holzerPolySize_subset_dagWidth (k : ℕ) (det : Bool) :
    HolzerPolySizeBPClass det ⊆ HolzerDagWidthClass k det := by
  classical
  rintro L ⟨B, C, e, hB, hL⟩
  let G : (n : ℕ) → HolzerDagProgram n
    | 0 => atEmpty L
    | n + 1 => withSpine (B (n + 1)) 0
  have ho : ∀ n, HolzerDagOrdered (G n) := by
    intro n
    cases n with
    | zero => exact atEmpty_ordered L
    | succ n => exact ordered_spine (B (n + 1)) 0 (hB (n + 1)).2.1
  refine ⟨G, 3, 3 * C * 2^e + 1, e, by decide, Nat.succ_pos _, ?_, ?_⟩
  · intro n
    refine ⟨ho n, ?_, ?_, ?_⟩
    · intro hdet
      cases n with
      | zero => exact atEmpty_det L
      | succ n => exact spine_det (B (n + 1)) 0 ((hB (n + 1)).2.2 hdet)
    · intro t
      have hwidth : (holzerDagLevel (G n) t).ncard ≤ 3 := by
        cases n with
        | zero =>
          calc
            _ ≤ (Set.univ : Set (Fin 1)).ncard := Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
            _ ≤ 3 := by simp
        | succ n => exact spine_width (B (n + 1)) 0 (hB (n + 1)).2.1 t
      exact hwidth.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    · intro t v hr
      have hv := (depth_le_size (G n) (ho n) t v hr).trans (Nat.le_of_lt v.isLt)
      refine hv.trans ?_
      cases n with
      | zero => simp [G, atEmpty]
      | succ n =>
        change 3 * (B (n + 1)).size + 1 ≤ (3 * C * 2 ^ e + 1) * (n + 1 + 1)^e
        have hb := (hB (n + 1)).1
        have hp : (n + 1 + 2)^e ≤ (2 * (n + 1 + 1))^e :=
          Nat.pow_le_pow_left (by omega) _
        have hs : 3 * (B (n + 1)).size ≤ 3 * C * 2^e * (n + 1 + 1)^e := by
          calc
            _ ≤ 3 * (C * (n + 1 + 2)^e) := Nat.mul_le_mul_left _ hb
            _ ≤ 3 * (C * (2 * (n + 1 + 1))^e) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
            _ = _ := by rw [mul_pow]; ac_rfl
        rw [Nat.add_mul, Nat.one_mul]
        have hpos : 0 < (n + 1 + 1)^e := Nat.pow_pos (by omega)
        omega
  · intro w
    cases w with
    | nil =>
      change [] ∈ L ↔ HolzerDagAccepts (atEmpty L) (HolzerBPInput [])
      by_cases h : [] ∈ L
      · refine iff_of_true h ⟨(atEmpty L).start, .refl, ?_⟩
        exact atEmpty_accept L _ h
      · refine iff_of_false h ?_
        rintro ⟨v, _, hv⟩
        rw [atEmpty_reject L v h] at hv
        cases hv
    | cons a w =>
      exact (hL (a :: w)).trans (spine_accepts (B (w.length + 1)) 0 _).symm

/-- With shortest-distance levels, the fixed-head equality in Lemma 12
would identify that fixed head class with the polynomial-size union. -/
theorem holzerDagWidthLemmaTwelve_implies_collapse {k : ℕ} {det : Bool}
    (hk : 0 < k) (h : HolzerNuClass Bool k det false = HolzerDagWidthClass k det) :
    HolzerNuClass Bool k det false = HolzerPolySizeBPClass det := by
  apply Set.Subset.antisymm
  · intro L hL
    exact (HolzerTheoremThirteenStatement_holds det L).mpr ⟨k,hk,hL⟩
  · rw [h]
    exact holzerPolySize_subset_dagWidth k det

/-- With shortest-distance levels, Corollary 11 would identify
nonuniform NC¹ with polynomial-size programs for both flags. -/
theorem holzerDagWidthCorollaryEleven_implies_collapse
    (h : HolzerDagWidthCorollaryElevenStatement) (det : Bool) :
    HolzerNCOneClass = HolzerPolySizeBPClass det := by
  apply Set.Subset.antisymm
  · rw [← HolzerBarringtonStatement_holds det]
    exact holzerConstantWidth_subset_polySize det
  · intro L hL
    obtain ⟨k, hk, hNu⟩ := (h det L).mpr (holzerPolySize_subset_dagWidth 0 det hL)
    rwa [HolzerTheoremFiveTwoStatement_holds k hk det .definedTime] at hNu

#print axioms holzerPolySize_subset_dagWidth
#print axioms holzerDagWidthLemmaTwelve_implies_collapse
#print axioms holzerDagWidthCorollaryEleven_implies_collapse

end Agafonov.Holzer
