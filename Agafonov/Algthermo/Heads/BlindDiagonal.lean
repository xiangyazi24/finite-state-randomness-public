module
public import Agafonov.Algthermo.Heads.BlindStageRates
@[expose] public section

/-!
# Delayed activation of tests on nested prefixes

The diagonal in the restricted blind separator (§2.5) activates
a larger finite test packet only once the current physical
prefix exceeds its threshold. Prefix growth guarantees that
every packet is eventually active.
-/

namespace Agafonov.Algthermo.Heads

open Filter Multihead

noncomputable section

private theorem prefixChain_padding {α : Type*} (w : ℕ → List α)
    (h : ∀ n, ∃ v, w (n+1) = w n++v) {s t : ℕ} (hst : s ≤ t) :
    ∃ v, w t = w s++v := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => exact ⟨[],by simp⟩
  | succ d ih =>
    obtain ⟨v,hv⟩ := ih (Nat.le_add_right _ _)
    obtain ⟨u,hu⟩ := h (s+d)
    refine ⟨v++u,?_⟩
    rw [show s+(d+1) = s+d+1 by omega,hu,hv,List.append_assoc]

/-- A chain of strictly longer words with consistent prefixes
determines a tape agreeing with every complete word. -/
theorem nestedPrefix_tape {α : Type*} (w : ℕ → List α)
    (hword : ∀ n, ∃ v, w (n+1) = w n++v)
    (hlen : StrictMono (fun n => (w n).length)) :
    ∃ x : ℕ → α, ∀ n, prefixList x (w n).length = w n := by
  let x (i : ℕ) : α := (w (i+1))[i]'((Nat.lt_succ_self i).trans_le (hlen.id_le _))
  refine ⟨x,fun n => ?_⟩
  apply List.ext_getElem (prefix_length _ _)
  intro i _ hi
  rw [show (prefixList x (w n).length)[i] = x i by simp [prefixList]]
  rcases le_total n (i+1) with h | h
  · obtain ⟨u,hu⟩ := prefixChain_padding w hword h
    unfold x
    simp only [hu,List.getElem_append_left hi]
  · obtain ⟨u,hu⟩ := prefixChain_padding w hword h
    unfold x
    have hj : i < (w (i+1)).length := (Nat.lt_succ_self i).trans_le (hlen.id_le _)
    simp only [hu,List.getElem_append_left hj]

/-- If each prepared word long enough for a finite packet has a
strictly longer successful extension, a single nested chain
passes every fixed packet eventually. -/
theorem blindDelayed_prefix_chain
    (prepared : List (Fin 2) → Prop) (threshold : ℕ → ℕ)
    (passes : ℕ → List (Fin 2) → List (Fin 2) → Prop)
    (seed : List (Fin 2)) (hseed : prepared seed) (hstart : threshold 0 ≤ seed.length)
    (hstep : ∀ k u, prepared u → threshold k ≤ u.length →
      ∃ v, prepared (u++v) ∧ 0 < v.length ∧ passes k u (u++v)) :
    ∃ x : ℕ → Fin 2, ∃ w : ℕ → List (Fin 2), ∃ active : ℕ → ℕ,
      w 0 = seed ∧ (∀ n, prefixList x (w n).length = w n) ∧
      StrictMono (fun n => (w n).length) ∧
      (∀ n, prepared (w n) ∧ passes (active n) (w n) (w (n+1))) ∧
      Tendsto active atTop atTop := by
  let S := {p : List (Fin 2) × ℕ // prepared p.1 ∧ threshold p.2 ≤ p.1.length}
  let ext (s : S) := Classical.choose (hstep s.val.2 s.val.1 s.property.1 s.property.2)
  have he (s : S) := Classical.choose_spec (hstep s.val.2 s.val.1 s.property.1 s.property.2)
  let newWord (s : S) := s.val.1++ext s
  have hlen (s : S) : s.val.1.length ≤ (newWord s).length := by simp [newWord]
  let next (s : S) : S :=
    ⟨(newWord s, if threshold (s.val.2+1) ≤ (newWord s).length then s.val.2+1 else s.val.2),
      (he s).1, by
        dsimp only
        split
        · assumption
        · exact s.property.2.trans (hlen s)⟩
  let path : ℕ → S := Nat.rec ⟨(seed,0),hseed,hstart⟩ (fun _ s => next s)
  let w (s : ℕ) := (path s).val.1
  let active (s : ℕ) := (path s).val.2
  have hword (s : ℕ) : w (s+1) = w s++ext (path s) := rfl
  have hw : StrictMono (fun n => (w n).length) := by
    apply strictMono_nat_of_lt_succ
    intro s
    rw [hword,List.length_append]
    exact Nat.lt_add_of_pos_right (he (path s)).2.1
  have hactive (s : ℕ) : active (s+1) =
      if threshold (active s+1) ≤ (w (s+1)).length then active s+1 else active s := rfl
  have hm : Monotone active := by
    apply monotone_nat_of_le_succ
    intro s
    rw [hactive]
    split <;> omega
  have hun : ∀ K, ∃ s, K ≤ active s := by
    intro K
    induction K with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ K ih =>
      obtain ⟨s,hs⟩ := ih
      let t := max s (threshold (K+1))
      have ht : K ≤ active t := hs.trans (hm (le_max_left _ _))
      by_cases h : K+1 ≤ active t
      · exact ⟨t,h⟩
      · have he : active t = K := by omega
        have hg : threshold (active t+1) ≤ (w (t+1)).length := by
          rw [he]
          exact ((le_max_right _ _).trans (Nat.le_succ t)).trans (hw.id_le (t+1))
        exact ⟨t+1,by rw [hactive,ite_eq_left hg,he]⟩
  have hcofinal : Tendsto active atTop atTop := by
    apply tendsto_atTop.2
    intro K
    obtain ⟨s,hs⟩ := hun K
    exact (eventually_ge_atTop s).mono (fun _ h => hs.trans (hm h))
  obtain ⟨x,hx⟩ := nestedPrefix_tape w (fun s => ⟨_,hword s⟩) hw
  refine ⟨x,w,active,rfl,hx,hw,?_ ,hcofinal⟩
  intro s
  rw [hword]
  exact ⟨(path s).property.1,(he (path s)).2.2⟩

end
end Agafonov.Algthermo.Heads
