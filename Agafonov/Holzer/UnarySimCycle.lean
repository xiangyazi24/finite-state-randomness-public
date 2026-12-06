module
public import Agafonov.Holzer.UnarySimJump
public import Mathlib.Data.Finset.Card
@[expose] public section

/-!
# Cycles of the all-letter map
-/

namespace Agafonov.Holzer.Sim

variable {k : ℕ}

def Tab.Valid (t : Tab k) : Prop :=
  0 < t.q ∧ ∀ s < t.q, ∀ v s' m, t.act s v = some (s', m) → s' < t.q

def stp (t : Tab k) (s : ℕ) : ℕ × (Fin k → Fin 3) := (fS t s).getD (0, fun _ => 1)

def orb (t : Tab k) (s0 : ℕ) : ℕ → ℕ
  | 0 => s0
  | n + 1 => (stp t (orb t s0 n)).1

theorem fS_stp {t : Tab k} {s : ℕ} (h : (fS t s).isSome) : fS t s = some (stp t s) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  simp [stp, hv]

theorem orb_lt {t : Tab k} (hv : t.Valid) {s0 : ℕ} (hs0 : s0 < t.q)
    (hdef : ∀ n < t.q, (fS t (orb t s0 n)).isSome) :
    ∀ n ≤ t.q, orb t s0 n < t.q := by
  intro n
  induction n with
  | zero => intro _; exact hs0
  | succ n ih =>
    intro hn
    have h1 := ih (by omega)
    have h2 := fS_stp (hdef n (by omega))
    exact hv.2 _ h1 _ _ _ h2

theorem exists_cycle_pair {t : Tab k} (hv : t.Valid) {s0 : ℕ} (hs0 : s0 < t.q)
    (hdef : ∀ n < t.q, (fS t (orb t s0 n)).isSome) :
    ∃ a b, a < b ∧ b ≤ t.q ∧ orb t s0 a = orb t s0 b := by
  obtain ⟨a, ha, b, hb, hne, hab⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (t.q + 1))
      (t := Finset.range t.q) (f := orb t s0) (by rw [Finset.card_range, Finset.card_range]; omega)
      (fun n hn => Finset.mem_range.mpr
        (orb_lt hv hs0 hdef n (by have := Finset.mem_range.mp hn; omega)))
  simp only [Finset.mem_range] at ha hb
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, b, h, by omega, hab⟩
  · exact ⟨b, a, h, by omega, hab.symm⟩

theorem exists_frun {t : Tab k} (hv : t.Valid) {s0 : ℕ} (hs0 : s0 < t.q)
    (hdef : ∀ n < t.q, (fS t (orb t s0 n)).isSome) :
    ∃ F : FRun t (orb t s0 t.q), ∃ p, 0 < p ∧ p ≤ t.q ∧ F.σ p = orb t s0 t.q := by
  obtain ⟨a, b, hab, hbq, heq⟩ := exists_cycle_pair hv hs0 hdef
  have hshift : ∀ m, b ≤ m → orb t s0 m = orb t s0 (m - (b - a)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [← heq]; congr 1; omega
    | succ m hm ih =>
      have e : m + 1 - (b - a) = (m - (b - a)) + 1 := by omega
      rw [e]
      show (stp t (orb t s0 m)).1 = (stp t (orb t s0 (m - (b - a)))).1
      rw [ih]
  have hdefall : ∀ m, (fS t (orb t s0 m)).isSome := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m < t.q
      · exact hdef m hm
      · rw [hshift m (by omega)]
        exact ih _ (by omega)
  refine ⟨⟨fun n => orb t s0 (t.q + n), fun n => (stp t (orb t s0 (t.q + n))).2, rfl, ?_⟩,
    b - a, by omega, by omega, ?_⟩
  · intro n
    have := fS_stp (hdefall (t.q + n))
    show fS t (orb t s0 (t.q + n)) = some (orb t s0 (t.q + (n + 1)), _)
    rw [this]
    rfl
  · show orb t s0 (t.q + (b - a)) = orb t s0 t.q
    rw [hshift (t.q + (b - a)) (by omega)]
    congr 1
    omega

end Agafonov.Holzer.Sim
