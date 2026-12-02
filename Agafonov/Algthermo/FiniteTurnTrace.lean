import Agafonov.Algthermo.FiniteTurnDimension

/-!
# Finite input windows and monotone stack tails

A successful machine step consumes at most one input letter. Consequently
the trace through machine time t depends only on the first t input letters.
More generally, a defined finite trace persists under any extension that
preserves its available reads.

The finite-turn height theorem can be strengthened from adjacent steps
to arbitrary later machine times. The resulting order comparison also
controls the heights of finite-word stacks and their consumed segments.
-/

namespace Agafonov.Algthermo.Storage

namespace Control

variable {C : Type}

/-- A defined trace cannot read more input letters than machine steps. -/
theorem trace_read_le_time (M : Control C) (w : Word) :
    ∀ t c r, M.trace w t = some (c, r) → r ≤ t := by
  intro t
  induction t with
  | zero =>
      intro c r h
      change some (M.initial, 0) = some (c, r) at h
      have hr : 0 = r := congrArg Prod.snd (Option.some.inj h)
      omega
  | succ t ih =>
      intro c r h
      cases hprev : M.trace w t with
      | none =>
          simp [Control.trace, hprev] at h
      | some cr =>
          rcases cr with ⟨d, s⟩
          have hsbound : s ≤ t := ih d s hprev
          cases hsilent : M.silent d with
          | true =>
              cases hstep : M.advance d none with
              | none =>
                  simp [Control.trace, hprev, hsilent, hstep] at h
              | some d' =>
                  have hlast : some (d', s) = some (c, r) := by
                    simpa [Control.trace, hprev, hsilent, hstep] using h
                  have hsr : s = r :=
                    congrArg Prod.snd (Option.some.inj hlast)
                  omega
          | false =>
              cases hread : w[s]? with
              | none =>
                  simp [Control.trace, hprev, hsilent, hread] at h
              | some b =>
                  cases hstep : M.advance d (some b) with
                  | none =>
                      simp [Control.trace, hprev, hsilent, hread, hstep] at h
                  | some d' =>
                      have hlast : some (d', s + 1) = some (c, r) := by
                        simpa [Control.trace, hprev, hsilent, hread, hstep] using h
                      have hsr : s + 1 = r :=
                        congrArg Prod.snd (Option.some.inj hlast)
                      omega

/-- Agreement on the first t read positions determines the entire trace
at machine time t, including all intervening silent transitions. -/
theorem trace_eq_of_reads (M : Control C) (w v : Word) :
    ∀ t, (∀ j, j < t → w[j]? = v[j]?) →
      M.trace w t = M.trace v t := by
  intro t
  induction t with
  | zero =>
      intro _
      rfl
  | succ t ih =>
      intro hagree
      have hprior : M.trace w t = M.trace v t :=
        ih (fun j hj => hagree j (Nat.lt_trans hj (Nat.lt_succ_self t)))
      cases htrace : M.trace w t with
      | none =>
          simp [Control.trace, htrace, ← hprior]
      | some cr =>
          rcases cr with ⟨c, r⟩
          have hr : r ≤ t := trace_read_le_time M w t c r htrace
          have hread : w[r]? = v[r]? := hagree r (Nat.lt_succ_of_le hr)
          cases hsilent : M.silent c with
          | true =>
              simp [Control.trace, htrace, ← hprior, hsilent]
          | false =>
              simp [Control.trace, htrace, ← hprior, hsilent, hread]

/-- Every defined trace in a shorter word remains the same when all
available symbols in that word are preserved. Machine time may exceed
the number of letters, because silent steps do not read input. -/
theorem trace_of_available_reads (M : Control C) (w v : Word)
    (hagree : ∀ (j : ℕ) (b : Bit), w[j]? = some b → v[j]? = some b) :
    ∀ t c r, M.trace w t = some (c, r) →
      M.trace v t = some (c, r) := by
  intro t
  induction t with
  | zero =>
      intro c r h
      simpa [Control.trace] using h
  | succ t ih =>
      intro c r h
      cases hprev : M.trace w t with
      | none =>
          simp [Control.trace, hprev] at h
      | some cr =>
          rcases cr with ⟨d, s⟩
          have hvprev : M.trace v t = some (d, s) := ih d s hprev
          cases hsilent : M.silent d with
          | true =>
              cases hstep : M.advance d none with
              | none =>
                  simp [Control.trace, hprev, hsilent, hstep] at h
              | some d' =>
                  have hlast : some (d', s) = some (c, r) := by
                    simpa [Control.trace, hprev, hsilent, hstep] using h
                  calc
                    M.trace v (t + 1) = some (d', s) := by
                      simp [Control.trace, hvprev, hsilent, hstep]
                    _ = some (c, r) := hlast
          | false =>
              cases hread : w[s]? with
              | none =>
                  simp [Control.trace, hprev, hsilent, hread] at h
              | some b =>
                  have hvread : v[s]? = some b := hagree s b hread
                  cases hstep : M.advance d (some b) with
                  | none =>
                      simp [Control.trace, hprev, hsilent, hread, hstep] at h
                  | some d' =>
                      have hlast : some (d', s + 1) = some (c, r) := by
                        simpa [Control.trace, hprev, hsilent, hread, hstep] using h
                      calc
                        M.trace v (t + 1) = some (d', s + 1) := by
                          simp [Control.trace, hvprev, hsilent, hvread, hstep]
                        _ = some (c, r) := hlast

/-- The first t tape letters determine the first t machine steps,
even when the longer word has additional letters. -/
theorem trace_initial_window (M : Control C) (x : Tape)
    (t n : ℕ) (htn : t ≤ n) :
    M.trace (prefixList x n) t = M.trace (prefixList x t) t := by
  apply trace_eq_of_reads M (prefixList x n) (prefixList x t) t
  intro j hj
  have hjn : j < n := lt_of_lt_of_le hj htn
  have hn : (prefixList x n)[j]? = some (x j) := by
    simp [prefixList, hjn]
  have ht : (prefixList x t)[j]? = some (x j) := by
    simp [prefixList, hj]
  exact hn.trans ht.symm

/-- Any successful trace on a finite tape window remains successful
with exactly the same state and read count on a longer window. -/
theorem trace_window_extension_of_defined (M : Control C) (x : Tape)
    (n d t : ℕ) (c : C) (r : ℕ)
    (htrace : M.trace (prefixList x n) t = some (c, r)) :
    M.trace (prefixList x (n + d)) t = some (c, r) := by
  have hagree : ∀ (j : ℕ) (b : Bit),
      (prefixList x n)[j]? = some b →
        (prefixList x (n + d))[j]? = some b := by
    intro j b hj
    have hjn : j < n := by
      by_cases hlt : j < n
      · exact hlt
      · have hnone : (prefixList x n)[j]? = none := by
          simp [prefixList, hlt]
        rw [hnone] at hj
        cases hj
    have hjnd : j < n + d := lt_of_lt_of_le hjn (Nat.le_add_right n d)
    have hs : (prefixList x n)[j]? = some (x j) := by
      simp [prefixList, hjn]
    have hl : (prefixList x (n + d))[j]? = some (x j) := by
      simp [prefixList, hjnd]
    rw [hs] at hj
    have heq : x j = b := Option.some.inj hj
    exact hl.trans (congrArg some heq)
  exact trace_of_available_reads M
    (prefixList x n) (prefixList x (n + d))
    hagree t c r htrace

end Control

/-- Eventual adjacent monotonicity extends to every pair of later machine
times, provided the height is defined at every time. -/
theorem finiteTurns_height_tail_order
    (M : Pushdown) (x : Tape)
    (hdefined : ∀ t, ∃ h, M.height x t = some h)
    (hfinite : finiteTurns M x) :
    ∃ U, ∀ s t, U ≤ s → s ≤ t →
      ∃ a b : ℕ, M.height x s = some a ∧
        M.height x t = some b ∧ a ≤ b := by
  obtain ⟨U, hU⟩ :=
    height_eventually_nondecreasing_of_finiteTurns M x hdefined hfinite
  refine ⟨U, ?_⟩
  intro s t hUs hst
  induction t, hst using Nat.le_induction with
  | base =>
      obtain ⟨a, _, ha, _, _⟩ := hU s hUs
      exact ⟨a, a, ha, ha, le_rfl⟩
  | succ t hst ih =>
      obtain ⟨a, b, ha, hb, hab⟩ := ih
      obtain ⟨c, d, hc, hd, hcd⟩ :=
        hU t (hUs.trans hst)
      have hbc : b = c := Option.some.inj (hb.symm.trans hc)
      exact ⟨a, d, ha, hd, hab.trans (hbc.le.trans hcd)⟩

/-- The stack height traced from a finite tape window agrees with
the tape height at machine times covered by that window. -/
theorem stackAt_length_eq_height_of_time_le
    (G : PushdownGambler) (x : Tape) (n t : ℕ) (htn : t ≤ n) :
    (stackAt G (prefixList x n) t).length =
      (G.toPushdown.height x t).getD 0 := by
  unfold stackAt Pushdown.height
  rw [Control.trace_initial_window G.toPushdown.control x t n htn]
  cases htrace : G.toPushdown.control.trace (prefixList x t) t with
  | none =>
      simp
  | some cr =>
      rcases cr with ⟨c, r⟩
      simp

/-- On a finite-turn run with defined machine-time heights,
late finite-word stacks inherit the order of tape heights. -/
theorem finiteTurns_window_stacks_tail_order
    (G : PushdownGambler) (x : Tape)
    (hdefined : ∀ t, ∃ h, G.toPushdown.height x t = some h)
    (hfinite : finiteTurns G.toPushdown x) :
    ∃ U, ∀ n s t, U ≤ s → s ≤ t → t ≤ n →
      (stackAt G (prefixList x n) s).length ≤
        (stackAt G (prefixList x n) t).length := by
  obtain ⟨U, hU⟩ :=
    finiteTurns_height_tail_order G.toPushdown x hdefined hfinite
  refine ⟨U, ?_⟩
  intro n s t hUs hst htn
  obtain ⟨a, b, ha, hb, hab⟩ := hU s t hUs hst
  calc
    (stackAt G (prefixList x n) s).length =
        (G.toPushdown.height x s).getD 0 :=
      stackAt_length_eq_height_of_time_le G x n s (hst.trans htn)
    _ = a := by rw [ha]; rfl
    _ ≤ b := hab
    _ = (G.toPushdown.height x t).getD 0 := by rw [hb]; rfl
    _ = (stackAt G (prefixList x n) t).length :=
      (stackAt_length_eq_height_of_time_le G x n t htn).symm

/-- When stack height is nondecreasing along the tail containing
a block, its consumed segment contains at most one cell. -/
theorem consumedSegment_length_le_one_of_stack_tail_order
    (G : PushdownGambler) (w : Word) (k i U : ℕ)
    (hstart : U ≤ snapshotClock G w (i * k))
    (horder : ∀ s t, U ≤ s → s ≤ t →
      (stackAt G w s).length ≤ (stackAt G w t).length) :
    (consumedSegment G w k i).length ≤ 1 := by
  apply consumedSegment_length_le_one_of_block_lower_bound G w k i
  intro t ht
  have htime : snapshotClock G w (i * k) ≤ t := by
    unfold blockTimes at ht
    obtain ⟨d, _, hd⟩ := List.mem_range'.mp ht
    omega
  exact horder _ _ hstart htime

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.Control.trace_read_le_time
#print axioms Agafonov.Algthermo.Storage.Control.trace_eq_of_reads
#print axioms Agafonov.Algthermo.Storage.Control.trace_of_available_reads
#print axioms Agafonov.Algthermo.Storage.Control.trace_initial_window
#print axioms Agafonov.Algthermo.Storage.Control.trace_window_extension_of_defined
#print axioms Agafonov.Algthermo.Storage.finiteTurns_height_tail_order
#print axioms Agafonov.Algthermo.Storage.stackAt_length_eq_height_of_time_le
#print axioms Agafonov.Algthermo.Storage.finiteTurns_window_stacks_tail_order
#print axioms Agafonov.Algthermo.Storage.consumedSegment_length_le_one_of_stack_tail_order
