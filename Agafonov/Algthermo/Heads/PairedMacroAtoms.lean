module
public import Agafonov.Algthermo.Heads.RejoiningLocalAtoms
@[expose] public section

/-!
# Rejoining atoms with prescribed macro-block continuations

In the opposite-parity paired clock of *Selection-based
multi-head Kamae–Weiss* (§3.14), initial macro draws provide
the duration alternatives. The unused continuation arrays
can differ between blocks while both alternatives rejoin.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory
open scoped ENNReal

noncomputable section

/-- The uniform marker alphabet can be fixed independently of
the per-block overflow arrays. Freeze those arrays and include
the block counter in the entering state. -/
theorem pairedMacro_atom {W Q : Type*} [DecidableEq W] [Fintype W] [Nonempty W]
    [MeasurableSpace W] [MeasurableSingletonClass W]
    (step : ℕ → Q → W → Q) (cost : ℕ → Q → W → ℤ) (endCost : ℕ → Q → ℤ)
    (u v : ℕ → Q → W) (hne : ∀ i s, u i s ≠ v i s)
    (hjoin : ∀ i s, step i s (u i s) = step i s (v i s))
    (d : ℤ) (hd : d ≠ 0) (hcost : ∀ i s, cost i s (v i s)-cost i s (u i s) = d)
    (s : Q) (N : ℕ) (y : ℤ) :
    let move (p : ℕ × Q) (a : W) := (p.1+1,step p.1 p.2 a)
    let weight (p : ℕ × Q) (a : W) := cost p.1 p.2 a
    let terminal (p : ℕ × Q) := endCost p.1 p.2
    let c : ℝ := Fintype.card W
    finiteUniformLaw (Fin N → W) {w | rejoiningPathWeight move weight terminal (0,s) (List.ofFn w) = y} ≤
      ENNReal.ofReal ((2*c+Real.sqrt (4*c))/Real.sqrt ((N : ℝ)+1)) := by
  intro move weight terminal c
  let lo (p : ℕ × Q) := u p.1 p.2
  let hi (p : ℕ × Q) := v p.1 p.2
  have hm := rejoiningLocalAtom_le move weight terminal lo hi (fun p => hne p.1 p.2)
    (fun p => Prod.ext rfl (hjoin p.1 p.2)) d hd (fun p => hcost p.1 p.2) (0,s) N y
  refine hm.trans ?_
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  exact (add_comm _ _).le.trans (rejoiningAtom_bound_sqrt (Fintype.card W) N Fintype.card_pos)

end
end Agafonov.Algthermo.Heads
