import Agafonov.Becher.Bch41JoinNormal

/-!
# Proposition 4.2 of Becher, Carton and Heiber

If `y` is normal and `ρ(x/y) = 1`, then the join `x ∨ y` is normal.  The proof of Theorem 4.1
(`join_normal`) uses only these two facts, so this is the statement it actually proves.
-/

namespace Agafonov.Becher

/-- Proposition 4.2: a normal oracle `y` that does not help to compress `x` at all makes the
join `x ∨ y` normal. -/
theorem proposition_four_two {b : ℕ} (hb : 2 ≤ b) (x y : ℕ → Fin b)
    (hy : IsNormal y) (h : rhoCond x y = 1) : IsNormal (join x y) := by
  by_contra hxy
  obtain ⟨r, c, c', d, m, hr, hm, l, l', hll, h1, h2⟩ := join_not_normal_defect hb hy hxy
  have hlt := block_frequency_defect hb x y r hr c c' d m hm l l' hll h1 h2
  rw [h] at hlt
  exact lt_irrefl _ hlt

end Agafonov.Becher

#print axioms Agafonov.Becher.proposition_four_two
