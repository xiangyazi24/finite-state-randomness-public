import Agafonov.Algthermo.AdaptiveTrailerLookahead

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators

/-- A control state together with its currently observed side letter. -/
def trailerVertex {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) : Fin q × Fin b :=
  (G.betState x n, x (G.position x n 0))

def trailerVertexStep {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (v : Fin q × Fin b) (a : Fin b) : Fin q × (Fin 1 → Bool) :=
  G.step v.1 (fun _ => v.2) a

theorem trailerVertexStep_actual {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) :
    trailerVertexStep G (trailerVertex G x n) (x n) =
      G.step (G.betState x n) (fun i => x (G.position x n i)) (x n) := by
  have hobs : (fun _ : Fin 1 => x (G.position x n 0)) =
      (fun i : Fin 1 => x (G.position x n i)) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  change G.step (G.betState x n)
    (fun _ => x (G.position x n 0)) (x n) = _
  rw [hobs]

theorem trailerVertex_state_succ {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) :
    (trailerVertex G x (n + 1)).1 =
      (trailerVertexStep G (trailerVertex G x n) (x n)).1 :=
  (congrArg Prod.fst (trailerVertexStep_actual G x n)).symm

theorem trailerVertex_position_succ {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n : ℕ) :
    G.position x (n + 1) 0 = G.position x n 0 +
      ((trailerVertexStep G (trailerVertex G x n) (x n)).2 0).toNat :=
  (congrArg (fun st : Fin q × (Fin 1 → Bool) =>
    G.position x n 0 + (st.2 0).toNat)
    (trailerVertexStep_actual G x n)).symm

/-- A finite walk records the newly entered side letters and all
leader letters. An advance may enter any side letter. -/
inductive TrailerWalk {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1) :
    (Fin q × Fin b) → List (Fin b) → List (Fin b) →
      (Fin q × Fin b) → Prop where
  | nil (v : Fin q × Fin b) : TrailerWalk G v [] [] v
  | hold {v r : Fin q × Fin b} {u w : List (Fin b)}
      (a : Fin b)
      (hm : (trailerVertexStep G v a).2 0 = false)
      (h : TrailerWalk G ((trailerVertexStep G v a).1, v.2) u w r) :
      TrailerWalk G v u (a :: w) r
  | advance {v r : Fin q × Fin b} {u w : List (Fin b)}
      (a c : Fin b)
      (hm : (trailerVertexStep G v a).2 0 = true)
      (h : TrailerWalk G ((trailerVertexStep G v a).1, c) u w r) :
      TrailerWalk G v (c :: u) (a :: w) r

theorem trailerWalk_append {b q : ℕ}
    {G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1}
    {v r : Fin q × Fin b} {u w : List (Fin b)}
    (h : TrailerWalk G v u w r) :
    ∀ {t : Fin q × Fin b} {u' w' : List (Fin b)},
      TrailerWalk G r u' w' t →
      TrailerWalk G v (u ++ u') (w ++ w') t := by
  induction h with
  | nil _ =>
      intro t u' w' ht
      simpa only [List.nil_append] using ht
  | hold a hm _ ih =>
      intro t u' w' ht
      exact TrailerWalk.hold a hm (ih ht)
  | advance a c hm _ ih =>
      intro t u' w' ht
      exact TrailerWalk.advance a c hm (ih ht)

/-- A walk with at least one advance supplies a walk with exactly one
advance, entering any prescribed letter. -/
theorem trailerWalk_oneAdvance {b q : ℕ}
    {G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1}
    {v r : Fin q × Fin b} {u w : List (Fin b)}
    (h : TrailerWalk G v u w r) :
    u ≠ [] → ∀ c : Fin b, ∃ w' : List (Fin b), ∃ t : Fin q,
      TrailerWalk G v [c] w' (t, c) := by
  induction h with
  | nil _ =>
      intro hu
      exact (hu rfl).elim
  | hold a hm _ ih =>
      intro hu c
      obtain ⟨w', t, ht⟩ := ih hu c
      exact ⟨a :: w', t, TrailerWalk.hold a hm ht⟩
  | advance a _ hm _ _ =>
      intro _ c
      exact ⟨[a], _, TrailerWalk.advance a c hm (TrailerWalk.nil _)⟩

/-- An actual interval gives a walk, with one recorded side letter
per physical advance and one leader letter per physical time. -/
theorem actualTrailerWalk {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (n k : ℕ) :
    ∃ u w : List (Fin b),
      TrailerWalk G (trailerVertex G x n) u w (trailerVertex G x (n + k)) ∧
      u.length + G.position x n 0 = G.position x (n + k) 0 ∧
      w.length = k := by
  induction k generalizing n with
  | zero =>
      exact ⟨[], [], TrailerWalk.nil _, Nat.zero_add _, rfl⟩
  | succ k ih =>
      obtain ⟨u, w, hw, hp, hwlen⟩ := ih (n + 1)
      have ht : n + 1 + k = n + (k + 1) := by omega
      rw [ht] at hw hp
      have hs := trailerVertex_state_succ G x n
      have hpos := trailerVertex_position_succ G x n
      cases hm : (trailerVertexStep G (trailerVertex G x n) (x n)).2 0 with
      | false =>
          have hp' : G.position x (n + 1) 0 = G.position x n 0 := by
            simpa [hm] using hpos
          have hv : trailerVertex G x (n + 1) =
              ((trailerVertexStep G (trailerVertex G x n) (x n)).1,
                (trailerVertex G x n).2) :=
            Prod.ext hs (congrArg x hp')
          rw [hv] at hw
          refine ⟨u, x n :: w, TrailerWalk.hold (x n) hm hw, ?_, ?_⟩
          · omega
          · simp [hwlen]
      | true =>
          have hp' : G.position x (n + 1) 0 = G.position x n 0 + 1 := by
            simpa [hm] using hpos
          let c := (trailerVertex G x (n + 1)).2
          have hv : trailerVertex G x (n + 1) =
              ((trailerVertexStep G (trailerVertex G x n) (x n)).1, c) :=
            Prod.ext hs rfl
          rw [hv] at hw
          refine ⟨c :: u, x n :: w,
            TrailerWalk.advance (x n) c hm hw, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · simp [hwlen]

private theorem shiftedWord_head_tail {α : Type*}
    (x : ℕ → α) (n : ℕ) (a : α) (w : List α)
    (h : prefixList (fun j => x (n + j)) (w.length + 1) = a :: w) :
    x n = a ∧ prefixList (fun j => x (n + 1 + j)) w.length = w := by
  have hsplit :
      prefixList (fun j => x (n + j)) (1 + w.length) =
        [x n] ++ prefixList (fun j => x (n + 1 + j)) w.length := by
    rw [prefix_add]
    simp [prefixList, Nat.add_assoc]
  have hlen : w.length + 1 = 1 + w.length := by omega
  rw [hlen, hsplit] at h
  exact List.cons.inj (by simpa using h)

private theorem initialWord_of_append {α : Type*}
    (y : ℕ → α) (u v : List α)
    (h : prefixList y (u ++ v).length = u ++ v) :
    prefixList y u.length = u := by
  have heq : prefixList y u.length ++
      prefixList (fun i => y (u.length + i)) v.length = u ++ v := by
    rw [← prefix_add]
    simpa only [List.length_append] using h
  have hleft : (prefixList y u.length ++
        prefixList (fun i => y (u.length + i)) v.length).take u.length =
      prefixList y u.length := by
    rw [List.take_append_of_le_length (by simp)]
    simpa only [prefix_length] using
      (show (prefixList y u.length).take (prefixList y u.length).length =
        prefixList y u.length from List.take_length)
  calc
    _ = (prefixList y u.length ++
        prefixList (fun i => y (u.length + i)) v.length).take u.length :=
      hleft.symm
    _ = (u ++ v).take u.length := congrArg (List.take u.length) heq
    _ = u := by rw [List.take_append_of_le_length (le_rfl), List.take_length]

/-- A walk is realized whenever the initial side word and leader
word agree with the tape. The terminal vertex is at the closed
physical endpoint, and the terminal side address is exact. -/
theorem trailerWalk_realized {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) {v r : Fin q × Fin b} {u w : List (Fin b)}
    (h : TrailerWalk G v u w r) :
    ∀ n, trailerVertex G x n = v →
      prefixList (fun j => x (G.position x n 0 + j))
        (v.2 :: u).length = v.2 :: u →
      prefixList (fun j => x (n + j)) w.length = w →
      trailerVertex G x (n + w.length) = r ∧
        G.position x (n + w.length) 0 = G.position x n 0 + u.length := by
  induction h with
  | nil v =>
      intro n hn _ _
      simpa only [List.length_nil, Nat.add_zero] using
        (show trailerVertex G x n = v ∧
            G.position x n 0 = G.position x n 0 from ⟨hn, rfl⟩)
  | @hold v r u w a hm _ ih =>
      intro n hn hside hlead
      obtain ⟨ha, htail⟩ := shiftedWord_head_tail x n a w hlead
      have hstep : trailerVertexStep G (trailerVertex G x n) (x n) =
          trailerVertexStep G v a := by rw [hn, ha]
      have hs : (trailerVertex G x (n + 1)).1 =
          (trailerVertexStep G v a).1 := by
        rw [trailerVertex_state_succ, hstep]
      have hp : G.position x (n + 1) 0 = G.position x n 0 := by
        simpa [hstep, hm] using trailerVertex_position_succ G x n
      have hv : trailerVertex G x (n + 1) =
          ((trailerVertexStep G v a).1, v.2) := by
        apply Prod.ext hs
        change x (G.position x (n + 1) 0) = v.2
        rw [hp]
        exact congrArg Prod.snd hn
      have hside' : prefixList (fun j => x (G.position x (n + 1) 0 + j))
          (v.2 :: u).length = v.2 :: u := by
        rw [hp]
        exact hside
      obtain ⟨hr, hpos⟩ := ih (n + 1) hv hside' htail
      have ht : n + (a :: w).length = n + 1 + w.length := by
        simp only [List.length_cons]
        omega
      rw [ht]
      exact ⟨hr, hpos.trans (congrArg (fun p => p + u.length) hp)⟩
  | @advance v r u w a c hm _ ih =>
      intro n hn hside hlead
      obtain ⟨ha, htail⟩ := shiftedWord_head_tail x n a w hlead
      obtain ⟨_, hsideTail⟩ := shiftedWord_head_tail x
        (G.position x n 0) v.2 (c :: u) hside
      have hread := (shiftedWord_head_tail x
        (G.position x n 0 + 1) c u hsideTail).1
      have hstep : trailerVertexStep G (trailerVertex G x n) (x n) =
          trailerVertexStep G v a := by rw [hn, ha]
      have hs : (trailerVertex G x (n + 1)).1 =
          (trailerVertexStep G v a).1 := by
        rw [trailerVertex_state_succ, hstep]
      have hp : G.position x (n + 1) 0 = G.position x n 0 + 1 := by
        simpa [hstep, hm] using trailerVertex_position_succ G x n
      have hv : trailerVertex G x (n + 1) =
          ((trailerVertexStep G v a).1, c) := by
        apply Prod.ext hs
        change x (G.position x (n + 1) 0) = c
        rw [hp]
        exact hread
      have hside' : prefixList (fun j => x (G.position x (n + 1) 0 + j))
          (c :: u).length = c :: u := by
        rw [hp]
        exact hsideTail
      obtain ⟨hr, hpos⟩ := ih (n + 1) hv hside' htail
      have ht : n + (a :: w).length = n + 1 + w.length := by
        simp only [List.length_cons]
        omega
      rw [ht]
      refine ⟨hr, ?_⟩
      simp only [List.length_cons]
      omega

/-- A start is covered if some walk reaches the target or leaves E
without consuming more side letters than the prescribed word. -/
def TrailerCovered {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (E : (Fin q × Fin b) → Prop) (target v : Fin q × Fin b)
    (U : List (Fin b)) : Prop :=
  ∃ w u rest : List (Fin b), ∃ r : Fin q × Fin b,
    U = u ++ rest ∧ TrailerWalk G v u w r ∧ (r = target ∨ ¬ E r)

theorem trailerCovered_extend {b q : ℕ}
    {G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1}
    {E : (Fin q × Fin b) → Prop} {target v : Fin q × Fin b}
    {U : List (Fin b)} (h : TrailerCovered G E target v U)
    (V : List (Fin b)) : TrailerCovered G E target v (U ++ V) := by
  obtain ⟨w, u, rest, r, he, hw, hr⟩ := h
  refine ⟨w, u, rest ++ V, r, ?_, hw, hr⟩
  rw [he, List.append_assoc]

private theorem trailerWalk_traverse {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (E : (Fin q × Fin b) → Prop) (target : Fin q × Fin b)
    (hadvance : ∀ v, E v → ∀ c : Fin b, ∃ w : List (Fin b), ∃ t : Fin q,
      TrailerWalk G v [c] w (t, c))
    (v : Fin q × Fin b) (U : List (Fin b)) :
    TrailerCovered G E target v U ∨
      ∃ w : List (Fin b), ∃ r : Fin q × Fin b,
        TrailerWalk G v U w r ∧ E r := by
  classical
  induction U generalizing v with
  | nil =>
      by_cases hv : E v
      · exact Or.inr ⟨[], v, TrailerWalk.nil v, hv⟩
      · exact Or.inl ⟨[], [], [], v, rfl, TrailerWalk.nil v, Or.inr hv⟩
  | cons c U ih =>
      by_cases hv : E v
      · obtain ⟨w, t, hw⟩ := hadvance v hv c
        rcases ih (t, c) with hcov | ⟨w', r, hr, he⟩
        · obtain ⟨w', u, rest, r, he, hr, hbad⟩ := hcov
          refine Or.inl ⟨w ++ w', c :: u, rest, r, ?_,
            trailerWalk_append hw hr, hbad⟩
          rw [he, List.cons_append]
        · exact Or.inr ⟨w ++ w', r, trailerWalk_append hw hr, he⟩
      · exact Or.inl ⟨[], [], c :: U, v, rfl, TrailerWalk.nil v, Or.inr hv⟩

private theorem trailerCovered_some_extension {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (E : (Fin q × Fin b) → Prop) (target : Fin q × Fin b)
    (hadvance : ∀ v, E v → ∀ c : Fin b, ∃ w : List (Fin b), ∃ t : Fin q,
      TrailerWalk G v [c] w (t, c))
    (hreach : ∀ v, E v → ∃ u w : List (Fin b), TrailerWalk G v u w target)
    (v : Fin q × Fin b) (U : List (Fin b)) :
    ∃ V : List (Fin b), TrailerCovered G E target v (U ++ V) := by
  rcases trailerWalk_traverse G E target hadvance v U with
      hcov | ⟨w, r, hr, he⟩
  · exact ⟨[], by simpa only [List.append_nil] using hcov⟩
  · obtain ⟨V, w', ht⟩ := hreach r he
    exact ⟨V, w ++ w', U ++ V, [], target,
      (List.append_nil _).symm, trailerWalk_append hr ht, Or.inl rfl⟩

/-- A common side word covers all starts with one prescribed initial
side letter. Witnessing leader lengths have a common positive bound. -/
theorem exists_common_trailer_word {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (E : (Fin q × Fin b) → Prop) (target : Fin q × Fin b)
    (hadvance : ∀ v, E v → ∀ c : Fin b, ∃ w : List (Fin b), ∃ t : Fin q,
      TrailerWalk G v [c] w (t, c))
    (hreach : ∀ v, E v → ∃ u w : List (Fin b), TrailerWalk G v u w target)
    (a : Fin b) :
    ∃ U : List (Fin b), ∃ M : ℕ, 0 < M ∧
      ∀ s : Fin q, ∃ w u rest : List (Fin b), ∃ r : Fin q × Fin b,
        w.length ≤ M ∧ U = u ++ rest ∧
          TrailerWalk G (s, a) u w r ∧ (r = target ∨ ¬ E r) := by
  classical
  have hbuild : ∀ S : Finset (Fin q), ∃ U : List (Fin b),
      ∀ s ∈ S, TrailerCovered G E target (s, a) U := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert s S _ ih =>
        obtain ⟨U, hU⟩ := ih
        obtain ⟨V, hV⟩ := trailerCovered_some_extension
          G E target hadvance hreach (s, a) U
        refine ⟨U ++ V, ?_⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact hV
        · exact trailerCovered_extend (hU t ht) V
  obtain ⟨U, hU⟩ := hbuild Finset.univ
  let w : Fin q → List (Fin b) :=
    fun s => Classical.choose (hU s (Finset.mem_univ s))
  let M : ℕ := (∑ s : Fin q, (w s).length) + 1
  refine ⟨U, M, Nat.succ_pos _, ?_⟩
  intro s
  obtain ⟨u, rest, r, he, hr, hbad⟩ :=
    Classical.choose_spec (hU s (Finset.mem_univ s))
  have hle : (w s).length ≤ ∑ t : Fin q, (w t).length :=
    Finset.single_le_sum (fun t _ => Nat.zero_le (w t).length)
      (Finset.mem_univ s)
  exact ⟨w s, u, rest, r, hle.trans (Nat.le_add_right _ _), he, hr, hbad⟩

/-- On an actual unbounded-trailer run, one nonempty side word and a
fixed positive trial length suffice. The distinguished leader word
may depend on the pre-read control state. Every matching trial has
a visit to the recurrent target in its closed physical interval. -/
theorem exists_actual_trailer_steering {b q : ℕ}
    (G : AdaptiveMultiheadGambler (Fin b) (Fin q) 1)
    (x : ℕ → Fin b) (target : Fin q × Fin b)
    (hun : ∀ K, ∃ n, K ≤ G.position x n 0)
    (hrec : ∀ N, ∃ n ≥ N, trailerVertex G x n = target)
    (a : Fin b) :
    ∃ U : List (Fin b), ∃ M : ℕ, U ≠ [] ∧ 0 < M ∧
      ∀ s : Fin q, ∃ w : List (Fin b), w.length = M ∧
        ∀ n, G.betState x n = s →
          prefixList (fun j => x (G.position x n 0 + j)) U.length = U →
          prefixList (fun j => x (n + j)) M = w →
          ∃ j ≤ M, trailerVertex G x (n + j) = target := by
  classical
  let E : (Fin q × Fin b) → Prop :=
    fun v => ∃ n, trailerVertex G x n = v
  have hreach : ∀ v, E v →
      ∃ u w : List (Fin b), TrailerWalk G v u w target := by
    intro v hv
    obtain ⟨n, hn⟩ := hv
    obtain ⟨m, hnm, hm⟩ := hrec n
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    obtain ⟨u, w, hw, _, _⟩ := actualTrailerWalk G x n k
    rw [hn, hm] at hw
    exact ⟨u, w, hw⟩
  have hadvance : ∀ v, E v → ∀ c : Fin b,
      ∃ w : List (Fin b), ∃ t : Fin q, TrailerWalk G v [c] w (t, c) := by
    intro v hv c
    obtain ⟨n, hn⟩ := hv
    obtain ⟨m, hm⟩ := hun (G.position x n 0 + 1)
    have hnm : n ≤ m := by
      by_cases h : n ≤ m
      · exact h
      · have hp : G.position x m 0 ≤ G.position x n 0 :=
          trailerPosition_monotone G x (le_of_not_ge h)
        omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    obtain ⟨u, w, hw, hp, _⟩ := actualTrailerWalk G x n k
    have hu : u ≠ [] := by
      intro he
      rw [he, List.length_nil] at hp
      omega
    rw [hn] at hw
    exact trailerWalk_oneAdvance hw hu c
  obtain ⟨U, M, hM, hU⟩ :=
    exists_common_trailer_word G E target hadvance hreach a
  refine ⟨a :: U, M, by simp, hM, ?_⟩
  intro s
  obtain ⟨w, u, rest, r, hwlen, hsideEq, hw, hbad⟩ := hU s
  let W := w ++ List.replicate (M - w.length) a
  have hW : W.length = M := by
    simp only [W, List.length_append, List.length_replicate]
    omega
  refine ⟨W, hW, ?_⟩
  intro n hs hside hlead
  have ha := (shiftedWord_head_tail x (G.position x n 0) a U hside).1
  have hv : trailerVertex G x n = (s, a) := Prod.ext hs ha
  have hwhole :
      prefixList (fun j => x (G.position x n 0 + j))
        ((a :: u) ++ rest).length = (a :: u) ++ rest := by
    rw [hsideEq] at hside
    simpa only [List.cons_append] using hside
  have hside' := initialWord_of_append
    (fun j => x (G.position x n 0 + j)) (a :: u) rest hwhole
  have hleadWhole : prefixList (fun j => x (n + j)) W.length = W := by
    rw [hW]
    exact hlead
  have hlead' := initialWord_of_append (fun j => x (n + j))
    w (List.replicate (M - w.length) a) hleadWhole
  have hr := (trailerWalk_realized G x hw n hv hside' hlead').1
  rcases hbad with he | he
  · exact ⟨w.length, hwlen, hr.trans he⟩
  · exact (he ⟨n + w.length, hr⟩).elim

end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.trailerVertexStep_actual
#print axioms Agafonov.Algthermo.trailerVertex_state_succ
#print axioms Agafonov.Algthermo.trailerVertex_position_succ
#print axioms Agafonov.Algthermo.trailerWalk_append
#print axioms Agafonov.Algthermo.trailerWalk_oneAdvance
#print axioms Agafonov.Algthermo.actualTrailerWalk
#print axioms Agafonov.Algthermo.trailerWalk_realized
#print axioms Agafonov.Algthermo.trailerCovered_extend
#print axioms Agafonov.Algthermo.exists_common_trailer_word
#print axioms Agafonov.Algthermo.exists_actual_trailer_steering
