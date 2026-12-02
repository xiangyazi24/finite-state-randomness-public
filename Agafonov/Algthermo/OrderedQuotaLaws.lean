import Agafonov.Algthermo.QuotaBlockLaw
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Ordered finite pushforward laws
A triangular family of finite maps with constant conditional
pushforward factors has a product pushforward.
-/

namespace Agafonov.Algthermo

open scoped BigOperators Classical
noncomputable section

/-- Integrate the last variable first and then the remaining variables.
The row law is imposed at every fixed value of the other variables. -/
theorem orderedQuotaLaw_sum :
    ∀ s : ℕ, ∀ (X Y : Fin s → Type)
      [∀ i,Fintype (X i)] [∀ i,Fintype (Y i)],
      ∀ (_seed : ∀ i,X i) (c : Fin s → ℝ)
      (emit : (∀ i,X i) → (∀ i,Y i)),
      (∀ i u v, (∀ j : Fin s,j.val ≤ i.val → u j=v j) → emit u i=emit v i) →
      (∀ i u (f : Y i → ℝ),
        (∑ v : X i,f (emit (Function.update u i v) i))=c i*∑ w : Y i,f w) →
      ∀ f : (∀ i,Y i) → ℝ,
        (∑ u : (∀ i,X i),f (emit u))=(∏ i,c i)*∑ w : (∀ i,Y i),f w := by
  intro s
  induction s with
  | zero =>
      intro X Y _ _ seed c emit _ _ f
      letI : Unique (∀ i : Fin 0,X i) :=
        ⟨⟨seed⟩,fun u => funext fun i => Fin.elim0 i⟩
      letI : Unique (∀ i : Fin 0,Y i) :=
        ⟨⟨emit seed⟩,fun u => funext fun i => Fin.elim0 i⟩
      simp
      exact congrArg f (Subsingleton.elim _ _)
  | succ s ih =>
      intro X Y _ _ seed c emit hdep hrow f
      let X' : Fin s → Type := fun i => X i.castSucc
      let Y' : Fin s → Type := fun i => Y i.castSucc
      let seed' : ∀ i,X' i := fun i => seed i.castSucc
      let last := Fin.last s
      let a₀ := seed last
      let emit' : (∀ i,X' i) → (∀ i,Y' i) :=
        fun u i => emit (Fin.snoc (α:=X) u a₀) i.castSucc
      have hsmall (u : ∀ i,X' i) (a : X last) (i : Fin s) :
          emit (Fin.snoc (α:=X) u a) i.castSucc=emit' u i := by
        apply hdep
        intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · intro hj
          have h := i.isLt
          change s ≤ i.val at hj
          omega
        · intro _
          simp only [Fin.snoc_castSucc]
      have hdep' (i : Fin s) (u v : ∀ i,X' i)
          (h : ∀ j : Fin s,j.val ≤ i.val → u j=v j) : emit' u i=emit' v i := by
        apply hdep
        intro j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · intro hj
          have H := i.isLt
          change s ≤ i.val at hj
          omega
        · intro hj
          simpa only [Fin.snoc_castSucc] using h k hj
      have hrow' (i : Fin s) (u : ∀ i,X' i) (g : Y' i → ℝ) :
          (∑ v : X' i,g (emit' (Function.update u i v) i)) =
            c i.castSucc*∑ w : Y' i,g w := by
        have he (v : X' i) :
            Fin.snoc (α:=X) (Function.update u i v) a₀ =
              Function.update (Fin.snoc (α:=X) u a₀) i.castSucc v := by
          rw [Fin.snoc_update]
        change (∑ v : X' i,g (emit (Fin.snoc (α:=X)
          (Function.update u i v) a₀) i.castSucc)) = _
        simp_rw [he]
        exact hrow i.castSucc (Fin.snoc (α:=X) u a₀) g
      have hlastUpdate (u : ∀ i,X' i) (a : X last) :
          Function.update (Fin.snoc (α:=X) u a₀) last a = Fin.snoc (α:=X) u a := by
        rw [Fin.update_snoc_last]
      have hemit (u : ∀ i,X' i) (a : X last) :
          emit (Fin.snoc (α:=X) u a) =
            Fin.snoc (α:=Y) (emit' u) (emit (Fin.snoc (α:=X) u a) last) := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]
          exact hsmall u a i
      let g : (∀ i,Y' i) → ℝ := fun w => ∑ y : Y last,f (Fin.snoc (α:=Y) w y)
      have hlast (u : ∀ i,X' i) :
          (∑ a : X last,f (emit (Fin.snoc (α:=X) u a))) =
            c last*g (emit' u) := by
        have H := hrow last (Fin.snoc (α:=X) u a₀)
          (fun y => f (Fin.snoc (α:=Y) (emit' u) y))
        simp_rw [hlastUpdate u] at H
        calc
          _ = ∑ a : X last,f (Fin.snoc (α:=Y) (emit' u)
              (emit (Fin.snoc (α:=X) u a) last)) :=
            Finset.sum_congr rfl (fun a _ => congrArg f (hemit u a))
          _ = _ := H
      have hrest := ih X' Y' seed' (fun i => c i.castSucc) emit' hdep' hrow' g
      have hout : (∑ w : (∀ i,Y' i),g w)=∑ w : (∀ i,Y i),f w := by
        rw [← (Fin.snocEquiv Y).sum_comp f, Fintype.sum_prod_type]
        change (∑ w : (∀ i,Y' i), ∑ a : Y last, f (Fin.snoc (α:=Y) w a)) =
          ∑ a : Y last, ∑ w : (∀ i,Y' i), f (Fin.snoc (α:=Y) w a)
        exact Finset.sum_comm
          (f := fun (w : ∀ i,Y' i) (a : Y last) => f (Fin.snoc (α:=Y) w a))
      calc
        _ = ∑ u : (∀ i,X' i),∑ a : X last,f (emit (Fin.snoc (α:=X) u a)) := by
          rw [← (Fin.snocEquiv X).sum_comp (fun u => f (emit u)),
            Fintype.sum_prod_type]
          change (∑ a : X last, ∑ u : (∀ i,X' i), f (emit (Fin.snoc (α:=X) u a))) =
            ∑ u : (∀ i,X' i), ∑ a : X last, f (emit (Fin.snoc (α:=X) u a))
          exact Finset.sum_comm
            (f := fun (a : X last) (u : ∀ i,X' i) => f (emit (Fin.snoc (α:=X) u a)))
        _ = ∑ u : (∀ i,X' i),c last*g (emit' u) :=
          Finset.sum_congr rfl (fun u _ => hlast u)
        _ = c last*(∑ u : (∀ i,X' i),g (emit' u)) := by rw [Finset.mul_sum]
        _ = _ := by
          rw [hrest,hout,Fin.prod_univ_castSucc]
          ring

/-- Encode the normalized selected word as a tuple of the exact quota. -/
def quotaBlockTuple {b : ℕ} {Q : Type} (M : Selector (Fin b) Q)
    {n k : ℕ} (hk : k ≤ n) (s : Q) (w : Fin n → Fin b) : Fin k → Fin b :=
  fun j => (quotaBlockSelect M k s (List.ofFn w)).get ⟨j.val,by
    rw [quotaBlockSelect_length M k s (List.ofFn w) (by
      rw [List.length_ofFn]; exact hk)]
    exact j.isLt⟩

theorem quotaBlockTuple_word {b : ℕ} {Q : Type} (M : Selector (Fin b) Q)
    {n k : ℕ} (hk : k ≤ n) (s : Q) (w : Fin n → Fin b) :
    List.ofFn (quotaBlockTuple M hk s w)=quotaBlockSelect M k s (List.ofFn w) := by
  have H := quotaBlockSelect_length M k s (List.ofFn w) (by
    rw [List.length_ofFn]; exact hk)
  apply List.ext_getElem
  · rw [List.length_ofFn,H]
  · intro i hi hj
    rw [List.getElem_ofFn]; rfl

theorem quotaBlockTuple_sum {b : ℕ} {Q : Type} (M : Selector (Fin b) Q)
    {n k : ℕ} (hk : k ≤ n) (s : Q) (blank : Fin b)
    (f : (Fin k → Fin b) → ℝ) :
    (∑ w : Fin n → Fin b,f (quotaBlockTuple M hk s w)) =
      (b : ℝ)^(n-k)*∑ v : Fin k → Fin b,f v := by
  classical
  let read : List (Fin b) → Fin k → Fin b :=
    fun w j => (w[j.val]?).getD blank
  have hread (v : Fin k → Fin b) : read (List.ofFn v)=v := by
    funext j
    have H : j.val < (List.ofFn v).length := by
      rw [List.length_ofFn]
      exact j.isLt
    unfold read
    rw [List.getElem?_eq_getElem H]
    simp
  have hleft (w : Fin n → Fin b) :
      read (quotaBlockSelect M k s (List.ofFn w))=quotaBlockTuple M hk s w := by
    rw [← quotaBlockTuple_word M hk s w]
    exact hread _
  have H := quotaBlockSelect_sum M n k hk s (fun w => f (read w))
  simp only [hleft,hread] at H
  exact H

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.orderedQuotaLaw_sum
#print axioms Agafonov.Algthermo.quotaBlockTuple_word
#print axioms Agafonov.Algthermo.quotaBlockTuple_sum
