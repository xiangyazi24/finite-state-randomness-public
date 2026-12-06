module
public import Agafonov.Holzer.UnaryDiagGraph
public import Agafonov.Holzer.UnaryDiagCodeEx
@[expose] public section

/-!
# Explicit description of the children in the configuration graph

The child of `x` at port `(a, v)` exists iff the table maps state `a` and view `v` to the
state of `x` by a move `m` legal for `v`, and the vertex obtained from `x` by undoing `m`
(state `a`, positions `x + 1 - m`) has view `v` (Holzer 2002, Theorem 17).
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim

variable {k : ℕ}

/-- The view vector with a given index. -/
noncomputable def viewOfIdx (k j : ℕ) : Fin k → Fin 3 :=
  if h : j < 3 ^ k then Classical.choose (viewIdx_surjective k j h) else fun _ => 0

theorem viewIdx_viewOfIdx {j : ℕ} (hj : j < 3 ^ k) : viewIdx (viewOfIdx k j) = j := by
  unfold viewOfIdx
  rw [dite_eq_left hj]
  exact Classical.choose_spec (viewIdx_surjective k j hj)

theorem viewOfIdx_viewIdx (v : Fin k → Fin 3) : viewOfIdx k (viewIdx v) = v :=
  viewIdx_inj k (viewIdx_viewOfIdx (viewIdx_lt k v))

/-- The reversed move: undoing `m` shifts a head by `1 - m`. -/
def negM (m : Fin k → Fin 3) : Fin k → Fin 3 := fun i => 2 - m i

theorem sub_two_val : ∀ a : Fin 3, (2 - a).val = 2 - a.val := by decide

/-- A port decomposes into a state and a view. -/
theorem portOf_eq_iff {T : Tab k} {N : ℕ} (y : Vtx k T N) (i : Fin (T.q * 3 ^ k)) :
    portOf y = i ↔ y.1.val = i.val / 3 ^ k ∧ viewV y = viewOfIdx k (i.val % 3 ^ k) := by
  have hpos : 0 < 3 ^ k := by positivity
  have hi : (i.val / 3 ^ k) * 3 ^ k + i.val % 3 ^ k = i.val := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  have hj : i.val % 3 ^ k < 3 ^ k := Nat.mod_lt _ hpos
  constructor
  · intro h
    have h1 : y.1.val * 3 ^ k + viewIdx (viewV y) = i.val := congrArg Fin.val h
    obtain ⟨e1, e2⟩ := port_cancel y.1.val (i.val / 3 ^ k) (viewIdx (viewV y))
      (i.val % 3 ^ k) (viewIdx_lt k _) hj (h1.trans hi.symm)
    exact ⟨e1, by rw [← viewOfIdx_viewIdx (viewV y), e2]⟩
  · rintro ⟨e1, e2⟩
    apply Fin.ext
    show y.1.val * 3 ^ k + viewIdx (viewV y) = i.val
    rw [e2, viewIdx_viewOfIdx hj, e1]
    exact hi

theorem childV_eq_some_iff {T : Tab k} {N : ℕ} {x y : Vtx k T N} {i : Fin (T.q * 3 ^ k)} :
    childV N x i = some y ↔ succV N y = some x ∧ portOf y = i := by
  have h := (cfgGraph T N).port_iff x i y
  change childV N x i = some y ↔ (succV N y).map (fun x => (x, portOf y)) = some (x, i) at h
  rw [h]
  cases hs : succV N y with
  | none => simp
  | some z =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]

/-- The explicit condition for `y` to be the child of `x` at port `i`. -/
def ChildCond (T : Tab k) {N : ℕ} (x : Vtx k T N) (i : Fin (T.q * 3 ^ k))
    (y : Vtx k T N) : Prop :=
  ∃ m, T.act (i.val / 3 ^ k) (viewOfIdx k (i.val % 3 ^ k)) = some (x.1.val, m) ∧
    viewLegal (viewOfIdx k (i.val % 3 ^ k)) m ∧ y.1.val = i.val / 3 ^ k ∧
    (∀ j, (y.2 j).val + (m j).val = (x.2 j).val + 1) ∧
    viewV y = viewOfIdx k (i.val % 3 ^ k)

theorem child_iff {T : Tab k} {N : ℕ} (hN : 1 ≤ N) {x y : Vtx k T N}
    {i : Fin (T.q * 3 ^ k)} : childV N x i = some y ↔ ChildCond T x i y := by
  rw [childV_eq_some_iff]
  constructor
  · rintro ⟨hs, hp⟩
    obtain ⟨hy1, hy2⟩ := (portOf_eq_iff y i).1 hp
    obtain ⟨s', m, ha, hL, hc⟩ := (stepS_eq_some_iff N T _ _).1 (succV_eq_some.1 hs)
    have ha' : T.act y.1.val (viewV y) = some (s', m) := ha
    rw [hy1, hy2] at ha'
    have hc1 : x.1.val = s' := congrArg Prod.fst hc
    have hc2 : (fun j => (x.2 j).val) = fun j => mvp (m j) (y.2 j).val := congrArg Prod.snd hc
    have hv : viewLegal (viewV y) m := (legal_iff_viewLegal hN m _).1 hL
    refine ⟨m, ?_, ?_, hy1, ?_, hy2⟩
    · rw [ha', hc1]
    · rw [← hy2]
      exact hv
    · intro j
      have h1 : (x.2 j).val = mvp (m j) (y.2 j).val := congrFun hc2 j
      have h2 : m j = 0 → (y.2 j).val ≠ 0 := (hL j).1
      unfold mvp at h1
      by_cases hm : m j = 0
      · have hz : (m j).val = 0 := by rw [hm]; rfl
        have := h2 hm
        omega
      · have : (m j).val ≠ 0 := fun h' => hm (Fin.ext h')
        omega
  · rintro ⟨m, ha, hv, hy1, hpos, hy2⟩
    refine ⟨?_, (portOf_eq_iff y i).2 ⟨hy1, hy2⟩⟩
    rw [succV_eq_some]
    refine (stepS_eq_some_iff N T _ _).2 ⟨x.1.val, m, ?_, ?_, ?_⟩
    · show T.act y.1.val (viewV y) = some (x.1.val, m)
      rw [hy1, hy2]
      exact ha
    · apply (legal_iff_viewLegal hN m _).2
      rw [show (fun j => vw N ((cfgV y).2 j)) = viewV y from rfl, hy2]
      exact hv
    · refine Prod.ext rfl ?_
      funext j
      have h1 := hpos j
      show (x.2 j).val = mvp (m j) (y.2 j).val
      unfold mvp
      omega

/-- Undoing a move that produced a vertex is a legal reversed move. -/
theorem legal_negM {T : Tab k} {N : ℕ} (hN : 1 ≤ N) {x y : Vtx k T N} {m : Fin k → Fin 3}
    (h : ∀ j, (y.2 j).val + (m j).val = (x.2 j).val + 1) : viewLegal (viewV x) (negM m) := by
  intro j
  have h1 := h j
  have h2 := (y.2 j).isLt
  have h3 := sub_two_val (m j)
  constructor
  · intro h0 hz
    have e1 : (x.2 j).val = 0 := (vw_eq_zero_iff N _).1 h0
    have e2 : (negM m j).val = 0 := by rw [hz]; rfl
    have e3 : (negM m j).val = 2 - (m j).val := sub_two_val (m j)
    have := (m j).isLt
    omega
  · intro h0 hz
    have e1 : (x.2 j).val = N := (vw_eq_two_iff hN _).1 h0
    have e2 : (negM m j).val = 2 := by rw [hz]; rfl
    have e3 : (negM m j).val = 2 - (m j).val := sub_two_val (m j)
    omega

/-- A legal reversed move from a vertex yields a vertex. -/
theorem exists_pred_pos {T : Tab k} {N : ℕ} (hN : 1 ≤ N) (x : Vtx k T N)
    (m : Fin k → Fin 3) (a : Fin T.q) (hL : viewLegal (viewV x) (negM m)) :
    ∃ y : Vtx k T N, y.1 = a ∧ ∀ j, (y.2 j).val + (m j).val = (x.2 j).val + 1 := by
  have hb : ∀ j, (x.2 j).val + 1 - (m j).val < N + 1 := fun j => by
    have h1 := (x.2 j).isLt
    have h2 := (hL j).2
    have h3 := sub_two_val (m j)
    by_cases hm : m j = 0
    · have hz : (m j).val = 0 := by rw [hm]; rfl
      have hne : viewV x j ≠ 2 := fun h0 => by
        have e : negM m j = 2 := by
          show 2 - m j = 2
          rw [hm]
          rfl
        exact h2 h0 e
      have : (x.2 j).val ≠ N := fun e => hne (by
        show vw N (x.2 j).val = 2
        exact (vw_eq_two_iff hN _).2 e)
      omega
    · have : (m j).val ≠ 0 := fun h' => hm (Fin.ext h')
      omega
  have hge : ∀ j, (m j).val ≤ (x.2 j).val + 1 := fun j => by
    have h2 := (hL j).1
    have h3 := sub_two_val (m j)
    have hm3 := (m j).isLt
    by_contra hc
    have hx : (x.2 j).val = 0 := by omega
    have hv : viewV x j = 0 := (vw_eq_zero_iff N _).2 hx
    have hm2 : (m j).val = 2 := by omega
    have : negM m j = 0 := by
      apply Fin.ext
      show (2 - m j).val = 0
      rw [sub_two_val]
      omega
    exact h2 hv this
  refine ⟨(a, fun j => ⟨(x.2 j).val + 1 - (m j).val, hb j⟩), rfl, fun j => ?_⟩
  have := hge j
  show (x.2 j).val + 1 - (m j).val + (m j).val = (x.2 j).val + 1
  omega

end Agafonov.Holzer.Diag
