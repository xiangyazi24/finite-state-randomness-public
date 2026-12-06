module
public import Agafonov.Algthermo.AdaptiveRecurrence
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
@[expose] public section

/-!
# The asynchronous pairing tape

The three-head separation (§3.1) advances two cursors according to the
flag bits. A synchronized step pairs their new positions. This file
constructs the tape on every pair of flag streams, including streams
with only finitely many synchronized rounds.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped Classical

def pairingStep (a b : Fin 2) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.1 + if a = b ∨ a = 1 then 1 else 0,
   s.2.1 + if a = b ∨ b = 1 then 1 else 0,
   s.2.2 + if a = b then 1 else 0)

/-- Cursor positions and completed pair count at the start of a round. -/
def pairingRun (A B : ℕ → Fin 2) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | j+1 =>
    let s := pairingRun A B j
    pairingStep (A s.1) (B s.2.1) s

/-- Synchronized rounds use equal flags and advance both cursors. -/
def pairingSync (A B : ℕ → Fin 2) (j : ℕ) : Prop :=
  A (pairingRun A B j).1 = B (pairingRun A B j).2.1

/-- The second cursor advances at most one cell per round and never retreats. -/
theorem pairingSecond_mono (A B : ℕ → Fin 2) :
    Monotone (fun j => (pairingRun A B j).2.1) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [pairingRun]
  exact Nat.le_add_right _ _

/-- The first cursor also never retreats. -/
theorem pairingFirst_mono (A B : ℕ → Fin 2) :
    Monotone (fun j => (pairingRun A B j).1) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [pairingRun]
  exact Nat.le_add_right _ _

/-- A synchronization increments each cursor and the pair count by one.
The resulting positions are the new pair rather than the read positions. -/
theorem pairingRun_sync (A B : ℕ → Fin 2) (j : ℕ) (h : pairingSync A B j) :
    pairingRun A B (j + 1) =
      ((pairingRun A B j).1 + 1, (pairingRun A B j).2.1 + 1,
        (pairingRun A B j).2.2 + 1) := by
  unfold pairingSync at h
  rw [pairingRun]
  simp [pairingStep, h]

/-- Both coordinates of the pairs are strictly ordered by the rounds
that produce them. -/
theorem pairingEndpoints_strict (A B : ℕ → Fin 2) {i j : ℕ} (hij : i < j)
    (hj : pairingSync A B j) :
    (pairingRun A B (i + 1)).1 < (pairingRun A B (j + 1)).1 ∧
    (pairingRun A B (i + 1)).2.1 < (pairingRun A B (j + 1)).2.1 := by
  have ha := pairingFirst_mono A B (Nat.succ_le_of_lt hij)
  have hb := pairingSecond_mono A B (Nat.succ_le_of_lt hij)
  rw [pairingRun_sync A B j hj]
  exact ⟨Nat.lt_succ_of_le ha, Nat.lt_succ_of_le hb⟩

def pairingAt (A B : ℕ → Fin 2) (j k : ℕ) : Prop :=
  pairingSync A B j ∧ (pairingRun A B (j + 1)).2.1 = k

private theorem pairingAt_unique {A B : ℕ → Fin 2} {i j k : ℕ}
    (hi : pairingAt A B i k) (hj : pairingAt A B j k) : i = j := by
  rcases lt_trichotomy i j with hij | he | hji
  · have h := (pairingEndpoints_strict A B hij hj.1).2
    rw [hi.2, hj.2] at h
    exact (lt_irrefl _ h).elim
  · exact he
  · have h := (pairingEndpoints_strict A B hji hi.1).2
    rw [hi.2, hj.2] at h
    exact (lt_irrefl _ h).elim

noncomputable def maskedSource (A B U : ℕ → Fin 2) (j : ℕ) : Fin 2 := by
  classical
  let s := pairingRun A B (j + 1)
  exact U s.1 + if ∃ m : ℕ, s.2.2 = 2^m then A (j + 2) else 0

/-- The copy cell uses its unique synchronized source, with a flag mask
at power-of-two pair ranks. If no such pair occurs it uses its own bit. -/
noncomputable def pairingCopy (A B U V : ℕ → Fin 2) (k : ℕ) : Fin 2 := by
  classical
  exact if h : ∃ j, pairingAt A B j k then maskedSource A B U (Classical.choose h) else V k

/-- On a synchronized round, the second-coordinate data cell is given
by the unique source at the first-coordinate data cell. -/
theorem pairingCopy_of_sync (A B U V : ℕ → Fin 2) (j : ℕ)
    (h : pairingSync A B j) :
    pairingCopy A B U V (pairingRun A B (j + 1)).2.1 =
      U (pairingRun A B (j + 1)).1 +
        (if ∃ m : ℕ, (pairingRun A B (j + 1)).2.2 = 2^m then A (j + 2) else 0) := by
  classical
  have hs : pairingAt A B j (pairingRun A B (j + 1)).2.1 := ⟨h, rfl⟩
  have hn : ∃ i, pairingAt A B i (pairingRun A B (j + 1)).2.1 := ⟨j, hs⟩
  unfold pairingCopy
  rw [dite_eq_left hn, pairingAt_unique (Classical.choose_spec hn) hs]
  rfl

/-- The full tape has flag cells followed by one source and one copy cell. -/
noncomputable def pairingTape (A B U V : ℕ → Fin 2) (n : ℕ) : Fin 2 :=
  match n % 4 with
  | 0 => A (n / 4)
  | 1 => B (n / 4)
  | 2 => U (n / 4)
  | _ => pairingCopy A B U V (n / 4)

/-- The physical addresses of the four coordinates are exactly the aligned
addresses of the source definition, including block zero. -/
theorem pairingTape_roles (A B U V : ℕ → Fin 2) (n : ℕ) :
    pairingTape A B U V (4*n) = A n ∧ pairingTape A B U V (4*n+1) = B n ∧
    pairingTape A B U V (4*n+2) = U n ∧
    pairingTape A B U V (4*n+3) = pairingCopy A B U V n := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [pairingTape, show (4*n)%4 = 0 by omega, show (4*n)/4 = n by omega]
    rfl
  · rw [pairingTape, show (4*n+1)%4 = 1 by omega, show (4*n+1)/4 = n by omega]
    rfl
  · rw [pairingTape, show (4*n+2)%4 = 2 by omega, show (4*n+2)/4 = n by omega]
    rfl
  · rw [pairingTape, show (4*n+3)%4 = 3 by omega, show (4*n+3)/4 = n by omega]
    rfl

private theorem measurable_letterAt {Ω : Type*} [MeasurableSpace Ω]
    (x : Ω → ℕ → Fin 2) (hx : ∀ n, Measurable (fun z => x z n))
    (i : Ω → ℕ) (hi : Measurable i) : Measurable (fun z => x z (i z)) := by
  intro S hS
  have he : (fun z => x z (i z)) ⁻¹' S =
      ⋃ n : ℕ, (i ⁻¹' {n}) ∩ ((fun z => x z n) ⁻¹' S) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨i z, rfl, hz⟩
    · rintro ⟨n, hn, hz⟩
      simpa only [hn] using hz
  rw [he]
  exact MeasurableSet.iUnion (fun n => (hi (measurableSet_singleton n)).inter (hx n hS))

/-- Each finite round of the cursor process is a measurable function of
its two input flag streams. -/
theorem pairingRun_measurable {Ω : Type*} [MeasurableSpace Ω] (A B : Ω → ℕ → Fin 2)
    (hA : ∀ n, Measurable (fun z => A z n)) (hB : ∀ n, Measurable (fun z => B z n))
    (j : ℕ) : Measurable (fun z => pairingRun (A z) (B z) j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    let s := fun z => pairingRun (A z) (B z) j
    have ha := measurable_letterAt A hA (fun z => (s z).1) ih.fst
    have hb := measurable_letterAt B hB (fun z => (s z).2.1) ih.snd.fst
    let update : Fin 2 × Fin 2 × (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ :=
      fun v => pairingStep v.1 v.2.1 v.2.2
    exact (measurable_of_countable update).comp (ha.prodMk (hb.prodMk ih))

private theorem pairingCopy_measurable {Ω : Type*} [MeasurableSpace Ω]
    (A B U V : Ω → ℕ → Fin 2) (hA : ∀ n, Measurable (fun z => A z n))
    (hB : ∀ n, Measurable (fun z => B z n)) (hU : ∀ n, Measurable (fun z => U z n))
    (hV : ∀ n, Measurable (fun z => V z n)) (k : ℕ) :
    Measurable (fun z => pairingCopy (A z) (B z) (U z) (V z) k) := by
  let E (j : ℕ) : Set Ω := {z | pairingAt (A z) (B z) j k}
  have hE (j : ℕ) : MeasurableSet (E j) := by
    have hs := pairingRun_measurable A B hA hB j
    have hs' := pairingRun_measurable A B hA hB (j + 1)
    have ha := measurable_letterAt A hA (fun z => (pairingRun (A z) (B z) j).1) hs.fst
    have hb := measurable_letterAt B hB (fun z => (pairingRun (A z) (B z) j).2.1) hs.snd.fst
    exact (measurableSet_eq_fun ha hb).inter (hs'.snd.fst (measurableSet_singleton k))
  have hm (j : ℕ) : Measurable (fun z => maskedSource (A z) (B z) (U z) j) := by
    have hs := pairingRun_measurable A B hA hB (j + 1)
    have hu := measurable_letterAt U hU (fun z => (pairingRun (A z) (B z) (j + 1)).1) hs.fst
    let addMask : Fin 2 × ℕ × Fin 2 → Fin 2 := fun v =>
      v.1 + if ∃ m : ℕ, v.2.1 = 2^m then v.2.2 else 0
    exact (measurable_of_countable addMask).comp (hu.prodMk (hs.snd.snd.prodMk (hA (j + 2))))
  intro S hS
  have he : (fun z => pairingCopy (A z) (B z) (U z) (V z) k) ⁻¹' S =
      (⋃ j, E j ∩ ((fun z => maskedSource (A z) (B z) (U z) j) ⁻¹' S)) ∪
      ((⋃ j, E j)ᶜ ∩ ((fun z => V z k) ⁻¹' S)) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff, E, Set.mem_ofPred_eq]
    unfold pairingCopy
    by_cases hj : ∃ j, pairingAt (A z) (B z) j k
    · rw [dite_eq_left hj, or_iff_left (fun h => h.1 hj)]
      constructor
      · exact fun hz => ⟨Classical.choose hj, Classical.choose_spec hj, hz⟩
      · rintro ⟨j, haj, hz⟩
        simpa only [pairingAt_unique (Classical.choose_spec hj) haj] using hz
    · rw [dite_eq_right hj, or_iff_right (fun ⟨j,hj',_⟩ => hj ⟨j,hj'⟩)]
      exact ⟨fun hz => ⟨hj,hz⟩, And.right⟩
  rw [he]
  exact (MeasurableSet.iUnion (fun j => (hE j).inter (hm j hS))).union
    ((MeasurableSet.iUnion hE).compl.inter (hV k hS))

/-- The pairing law is a measurable map of four binary streams, with a
fallback for any coordinate that never participates in synchronization. -/
theorem pairingTape_measurable :
    Measurable (fun z : Fin 4 → ℕ → Fin 2 => pairingTape (z 0) (z 1) (z 2) (z 3)) := by
  have h (i : Fin 4) (n : ℕ) : Measurable (fun z : Fin 4 → ℕ → Fin 2 => z i n) :=
    (measurable_pi_apply n).comp (measurable_pi_apply i)
  apply Measurable.of_eval
  intro n
  have hb : n % 4 < 4 := Nat.mod_lt _ (by decide)
  generalize hmod : n % 4 = j at hb
  interval_cases j <;> simp only [pairingTape, hmod]
  · exact h 0 _
  · exact h 1 _
  · exact h 2 _
  · exact pairingCopy_measurable _ _ _ _ (h 0) (h 1) (h 2) (h 3) _

end Agafonov.Algthermo.Heads
