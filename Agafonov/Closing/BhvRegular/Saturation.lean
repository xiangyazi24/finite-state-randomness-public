module
public import Agafonov.FSD.StatementsBHV
@[expose] public section

/-!
# Saturation and finite-state extension functions

An extension function can be met from every initial state by one finite
word. This gives the saturation characterization used in Bourke,
Hitchcock and Vinodchandran (2005), Corollary 4.6.
-/

namespace Agafonov.Closing.BhvRegular

open FSD FSD.BHV

/-- Splitting a prefix at a specified length exposes the corresponding factor (BHV §4). -/
theorem pref_add_window (S : Sequence) (i l : ℕ) :
    pref S (i + l) = pref S i ++ window S i l :=
  prefix_add S i l

/-- Splitting a window into consecutive windows preserves their bits (BHV §4). -/
theorem window_add (S : Sequence) (i k n : ℕ) :
    window S i (k + n) = window S i k ++ window S (i + k) n := by
  simpa only [window, pref, Nat.add_assoc] using
    pref_add_window (fun j => S (i + j)) k n

/-- One finite word provides a match to a prescribed extension from each state (BHV §4). -/
theorem exists_word_meeting_each_state (M : Readout Bool Word) :
    ∃ u : Word, ∀ q : Fin M.states, ∃ a b : Word,
      u = a ++ M.label (a.foldl M.step q) ++ b := by
  classical
  have h (Q : Finset (Fin M.states)) :
      ∃ u : Word, ∀ q ∈ Q, ∃ a b : Word,
        u = a ++ M.label (a.foldl M.step q) ++ b := by
    induction Q using Finset.induction_on with
    | empty => exact ⟨[], by simp⟩
    | @insert q Q _ ih =>
      obtain ⟨u, hu⟩ := ih
      let v := M.label (u.foldl M.step q)
      refine ⟨u ++ v, ?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ⟨u, [], by rw [List.append_nil]⟩
      · obtain ⟨a, b, hab⟩ := hu r hr
        exact ⟨a, b ++ v, by rw [← List.append_assoc, ← hab]⟩
  obtain ⟨u, hu⟩ := h Finset.univ
  exact ⟨u, fun q => hu q (Finset.mem_univ _)⟩

private theorem pref_of_append_eq (S : Sequence) {i : ℕ} {a b : Word}
    (h : pref S i = a ++ b) : pref S a.length = a := by
  have hi : i = a.length + b.length := by
    simpa only [pref, List.length_ofFn, List.length_append] using congrArg List.length h
  rw [hi, pref_add_window] at h
  have ha := congrArg (List.take a.length) h
  simpa [List.take_append, pref] using ha

/-- Generic binary sequences are exactly the saturated binary sequences (BHV Corollary 4.6). -/
theorem generic_iff_saturated (S : Sequence) : IsGeneric S ↔ IsSaturated S := by
  constructor
  · intro h w
    let M : Readout Bool Word := ⟨1, 0, fun _ _ => 0, fun _ => w⟩
    obtain ⟨n, hn⟩ := h M
    change pref S (n + w.length) = pref S n ++ w at hn
    rw [pref_add_window] at hn
    exact ⟨n, List.append_cancel_left hn⟩
  · intro hs M
    obtain ⟨u, hu⟩ := exists_word_meeting_each_state M
    obtain ⟨i, hi⟩ := hs u
    obtain ⟨a, b, hab⟩ := hu ((pref S i).foldl M.step M.start)
    have hp := pref_add_window S i u.length
    rw [hi] at hp
    conv at hp => rhs; rw [hab]
    have hp' : pref S (i + u.length) =
        (pref S i ++ a ++ M.eval (pref S i ++ a)) ++ b := by
      simpa only [Readout.eval, List.foldl_append, List.append_assoc] using hp
    have hmatch := pref_of_append_eq S hp'
    have ha' : pref S (i + u.length) = (pref S i ++ a) ++
        (M.eval (pref S i ++ a) ++ b) := by
      rw [hp', List.append_assoc]
    have ha := pref_of_append_eq S ha'
    have hlen : (pref S i ++ a).length = i + a.length := by simp [pref]
    rw [hlen] at ha
    refine ⟨i + a.length, ?_⟩
    rw [ha]
    simpa only [List.length_append, hlen] using hmatch


end Agafonov.Closing.BhvRegular
