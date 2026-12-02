import Agafonov.Holzer.GenPackLength
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

namespace Agafonov.Holzer

noncomputable section

/-- Holzer, Lemma 12: the list-of-layers construction of LemmaTwelve
over an arbitrary query alphabet and an arbitrary finite slot type. -/
inductive HolzerPackLayerNode (β : Type) (n : ℕ) (S : Type) where
  | query (i : Fin n) (f : β → S)
  | split (l r : S)
  | relay (r : S)

def holzerPackLayerStep {β : Type} {n : ℕ} {S : Type} (x : Fin n → β)
    (v : HolzerPackLayerNode β n S) (r : S) : Prop :=
  match v with
  | .query i f => r = f (x i)
  | .split l u => r = l ∨ r = u
  | .relay u => r = u

def holzerPackLayerDet {β : Type} {n : ℕ} {S : Type} (v : HolzerPackLayerNode β n S) : Prop :=
  match v with
  | .split _ _ => False
  | _ => True

abbrev HolzerPackLayer (β : Type) (n : ℕ) (S : Type) := S → HolzerPackLayerNode β n S

def holzerPackPath {β : Type} {n : ℕ} {S : Type} (x : Fin n → β) :
    List (HolzerPackLayer β n S) → S → S → Prop
  | [], s, r => r = s
  | f :: fs, s, r => ∃ u, holzerPackLayerStep x (f s) u ∧ holzerPackPath x fs u r

theorem holzerPackPath_one {β : Type} {n : ℕ} {S : Type} (x : Fin n → β)
    (f : HolzerPackLayer β n S) (s r : S) :
    holzerPackPath x [f] s r ↔ holzerPackLayerStep x (f s) r := by
  constructor
  · rintro ⟨u,hu,he⟩
    change r = u at he
    subst u
    exact hu
  · intro h
    exact ⟨r,h,rfl⟩

theorem holzerPackPath_append {β : Type} {n : ℕ} {S : Type} (x : Fin n → β)
    (fs gs : List (HolzerPackLayer β n S)) (s r : S) :
    holzerPackPath x (fs ++ gs) s r ↔
      ∃ u, holzerPackPath x fs s u ∧ holzerPackPath x gs u r := by
  induction fs generalizing s with
  | nil =>
      constructor
      · intro h
        exact ⟨s,rfl,h⟩
      · rintro ⟨u,hu,h⟩
        change u = s at hu
        subst u
        exact h
  | cons f fs ih =>
      constructor
      · rintro ⟨v,hv,h⟩
        obtain ⟨u,hu,hg⟩ := (ih v).mp h
        exact ⟨u,⟨v,hv,hu⟩,hg⟩
      · rintro ⟨u,⟨v,hv,hu⟩,hg⟩
        exact ⟨v,hv,(ih v).mpr ⟨u,hu,hg⟩⟩

theorem holzerPackPath_relay {β : Type} {n : ℕ} {S : Type} (x : Fin n → β)
    (fs : List (HolzerPackLayer β n S)) (s r : S)
    (h : ∀ f ∈ fs, f s = .relay s) :
    holzerPackPath x fs s r ↔ r = s := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      have hf := h f (List.mem_cons_self ..)
      have ht : ∀ g ∈ fs, g s = .relay s :=
        fun g hg => h g (List.mem_cons_of_mem _ hg)
      constructor
      · rintro ⟨u,hu,hr⟩
        rw [hf] at hu
        change u = s at hu
        subst u
        exact (ih ht).mp hr
      · intro hr
        refine ⟨s,?_,(ih ht).mpr hr⟩
        rw [hf]
        rfl

def holzerPackNumberNode {β : Type} {n : ℕ} {S : Type} [Fintype S]
    (v : HolzerPackLayerNode β n S) : HolzerGenNode β n (Fintype.card S) :=
  match v with
  | .query i f => .query i (fun a => Fintype.equivFin S (f a))
  | .split l r => .split (Fintype.equivFin S l) (Fintype.equivFin S r)
  | .relay r => .relay (Fintype.equivFin S r)

theorem holzerPackNumberNode_step {β : Type} {n : ℕ} {S : Type} [Fintype S]
    (x : Fin n → β) (v : HolzerPackLayerNode β n S) (r : S) :
    HolzerGenBranchStep x (holzerPackNumberNode v) (Fintype.equivFin S r) ↔
      holzerPackLayerStep x v r := by
  cases v with
  | query i f => simp [holzerPackNumberNode, HolzerGenBranchStep, holzerPackLayerStep]
  | split l u => simp [holzerPackNumberNode,HolzerGenBranchStep,holzerPackLayerStep]
  | relay u => simp [holzerPackNumberNode,HolzerGenBranchStep,holzerPackLayerStep]

def holzerPackNumberProgram {β : Type} {n : ℕ} {S : Type} [Fintype S]
    (fs : List (HolzerPackLayer β n S)) (s : S) (F : S → Prop) : HolzerGenProgram β n := by
  classical
  exact ⟨Fintype.card S,fs.length,Fintype.equivFin S s,
    Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)),
    fun i j => holzerPackNumberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j))⟩

theorem holzerPackNumberProgram_reach {β : Type} {n : ℕ} {S : Type} [Fintype S]
    (fs : List (HolzerPackLayer β n S)) (s : S) (F : S → Prop) (x : Fin n → β)
    (t : ℕ) (ht : t ≤ fs.length) (r : S) :
    HolzerGenBPReach (holzerPackNumberProgram fs s F) x t (Fintype.equivFin S r) ↔
      holzerPackPath x (fs.take t) s r := by
  induction t generalizing r with
  | zero =>
      change Fintype.equivFin S r = Fintype.equivFin S s ↔ r = s
      exact (Fintype.equivFin S).injective.eq_iff
  | succ t ih =>
      have hlt : t < fs.length := by omega
      rw [List.take_succ_eq_append_getElem hlt,holzerPackPath_append]
      constructor
      · rintro ⟨h,u,hu,he⟩
        let v := (Fintype.equivFin S).symm u
        have hv : Fintype.equivFin S v = u := Equiv.apply_symm_apply _ _
        refine ⟨v,(ih (by omega) v).mp ?_,(holzerPackPath_one x _ _ _).mpr ?_⟩
        · rw [hv]
          exact hu
        · apply (holzerPackNumberNode_step x _ r).mp
          exact he
      · rintro ⟨v,hv,he⟩
        refine ⟨hlt,Fintype.equivFin S v,(ih (by omega) v).mpr hv,?_⟩
        have hh := (holzerPackNumberNode_step x ((fs[t]'hlt) v) r).mpr
          ((holzerPackPath_one x _ _ _).mp he)
        change HolzerGenBranchStep x
          (holzerPackNumberNode ((fs[t]'hlt) ((Fintype.equivFin S).symm (Fintype.equivFin S v))))
          (Fintype.equivFin S r)
        rw [Equiv.symm_apply_apply]
        exact hh

theorem holzerPackNumberProgram_accepts {β : Type} {n : ℕ} {S : Type} [Fintype S]
    (fs : List (HolzerPackLayer β n S)) (s : S) (F : S → Prop) (x : Fin n → β) :
    HolzerGenBPAccepts (holzerPackNumberProgram fs s F) x ↔
      ∃ r, holzerPackPath x fs s r ∧ F r := by
  classical
  constructor
  · rintro ⟨u,hu,hF⟩
    let r := (Fintype.equivFin S).symm u
    have he : Fintype.equivFin S r = u := Equiv.apply_symm_apply _ _
    have hr : HolzerGenBPReach (holzerPackNumberProgram fs s F) x fs.length
        (Fintype.equivFin S r) := by
      rw [he]
      exact hu
    have hp := (holzerPackNumberProgram_reach fs s F x fs.length le_rfl r).mp hr
    rw [List.take_length] at hp
    refine ⟨r,hp,?_⟩
    change u ∈ Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j)) at hF
    exact (Finset.mem_filter.mp hF).2
  · rintro ⟨r,hr,hF⟩
    refine ⟨Fintype.equivFin S r,?_ ,?_⟩
    · apply (holzerPackNumberProgram_reach fs s F x fs.length le_rfl r).mpr
      rw [List.take_length]
      exact hr
    · change Fintype.equivFin S r ∈
        Finset.univ.filter (fun j => F ((Fintype.equivFin S).symm j))
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Equiv.symm_apply_apply]
      exact hF

theorem holzerPackNumberProgram_det {β : Type} {n : ℕ} {S : Type} [Fintype S]
    (fs : List (HolzerPackLayer β n S)) (s : S) (F : S → Prop)
    (h : ∀ f ∈ fs, ∀ r, holzerPackLayerDet (f r)) :
    HolzerGenBPDeterministic (holzerPackNumberProgram fs s F) := by
  intro i j
  have hv : holzerPackLayerDet ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) :=
    h _ (List.getElem_mem i.isLt) _
  have hn : (holzerPackNumberProgram fs s F).nodes i j =
      holzerPackNumberNode ((fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j)) := rfl
  rw [hn]
  generalize (fs[i.val]'i.isLt) ((Fintype.equivFin S).symm j) = v at hv ⊢
  cases v with
  | query i f => trivial
  | split l r => exact hv
  | relay r => trivial

#print axioms holzerPackPath_one
#print axioms holzerPackPath_append
#print axioms holzerPackPath_relay
#print axioms holzerPackNumberNode_step
#print axioms holzerPackNumberProgram_reach
#print axioms holzerPackNumberProgram_accepts
#print axioms holzerPackNumberProgram_det

end

end Agafonov.Holzer
