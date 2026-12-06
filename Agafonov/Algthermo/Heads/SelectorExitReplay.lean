module
public import Agafonov.Algthermo.Heads.SelectorExitWordTail
public import Agafonov.Algthermo.Heads.SelectorReplayHole
@[expose] public section

/-!
# The actual noncontact replay at fixed selector boundaries

The causal source for *Selection-based multi-head Kamae–Weiss*
(§3.9.2) has a fixed finite test for each guessed source exit and
target entrance. The replay reproduces the middle word from its
fresh vector and the chosen earlier cylinder.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

noncomputable section

/-- Construct the old physical view from a fixed prefix and a
middle replay, filling the intervening source zone with zeros. -/
def selectorExitPastReplay {q : ℕ} (S : Selector (Fin 2) (Fin q)) (entry : Fin q)
    (g : ℕ → ℕ) (initial base : List (Fin 2)) (ref : SelectorCopyRoots → Fin 2)
    (R lag L t N : ℕ)
    (v : Fin ((lag-L)+((N-2*R)-(t-2*(R-lag+L)))) → Fin 2) : List (Fin 2) :=
  let e := R-lag+L
  let D := t-2*e
  let midAddr := selectorTargetFreshRoot e D (lag-L) ((N-2*R)-D)
  let x := selectorPatchRoots midAddr v ref
  let mid := selectorCausalWord S entry
    (fun i => x (.inl (rankCopyRoot g (2*e+i)))) (fun i => x (.inr (D+i))) (N-t)
  ((initial++base)++List.replicate (t-base.length) 0)++mid

/-- A real noncontact block has the same capital test as the
finite replay formed from the observed and fresh root vectors. -/
theorem selectorExitReplay_agrees {q r k : ℕ} (S : Selector (Fin 2) (Fin q))
    (s midEntry endEntry : Fin q) (G : AdaptiveMultiheadGambler (Fin 2) (Fin r) k)
    (state : Fin r) (pos : Fin k → ℕ) (g : ℕ → ℕ) (initial base hole : List (Fin 2))
    (a R L t N m : ℕ) (hlag : L < g a) (hspace : a+2*g a < R)
    (hflat : ∀ j, a ≤ j → j ≤ R+L → g j = g a) (htN : t ≤ N) (hm : m ≤ 2*L)
    (hcut : t = base.length+hole.length)
    (hbc : (S.select s base).length = 2*(R-g a))
    (hec : (S.select s (base++hole)).length = 2*(R-g a+L))
    (hes : S.run s (base++hole) = midEntry)
    (ref x : SelectorCopyRoots → Fin 2)
    (href : freshQueryWord (selectorCopyRoot S s g) ref base.length = base)
    (hx : freshQueryWord (selectorCopyRoot S s g) x base.length = base)
    (he : freshQueryWord (selectorCopyRoot S s g) x t = base++hole)
    (hnc : (S.select s (freshQueryWord (selectorCopyRoot S s g) x N)).length = 2*R)
    (hns : S.run s (freshQueryWord (selectorCopyRoot S s g) x N) = endEntry)
    (hmiss : ∀ i j, pos i ≤ j → j ≤ pos i+m →
      j < initial.length+base.length ∨ initial.length+t ≤ j) :
    let tape := freshQueryTape (selectorCopyRoot S s g) x
    let D := t-2*(R-g a+L)
    let E := N-2*R
    let u := x ∘ selectorZoneSourceRoot R (g a) L
    let v := x ∘ selectorExitFreshRoot R (g a) L D E m
    (blockTrace G (initial++prefixList tape N) state pos (prefixList (fun i => tape (N+i)) m)).factors =
      (blockTrace G (selectorExitPastReplay S midEntry g initial base ref R (g a) L t N
        (fun i => v (i.castAdd (L+m)))) state pos
        (selectorCopiedWord S endEntry u (fun i => v (i.natAdd ((g a-L)+(E-D)))))).factors := by
  intro tape D E u v
  let e := R-g a+L
  let M := g a-L
  let A := selectorTargetFreshRoot e D M (E-D)
  let mid (z : SelectorCopyRoots → Fin 2) := selectorCausalWord S midEntry
    (fun i => z (.inl (rankCopyRoot g (2*e+i)))) (fun i => z (.inr (D+i))) (N-t)
  let patched := selectorPatchRoots A (x ∘ A) ref
  have hN : freshQueryWord (selectorCopyRoot S s g) x N = (base++hole)++mid x := by
    rw [← Nat.add_sub_of_le htN,selectorCopyWord_append_boundary]
    simp only [he,hec,hes,mid,e,D]
  have hmidK : (S.select midEntry (mid x)).length = 2*M := by
    rw [hN,Selector.select_append,List.length_append,hec,hes] at hnc
    dsimp only [M]
    omega
  have hmidL : (mid x).length = N-t := selectorCausalWord_length S midEntry _ _ _
  have hD : (N-t)-2*M = E-D := by
    have hlen : (freshQueryWord (selectorCopyRoot S s g) x N).length = N := by
      rw [← freshQueryTape_word,prefix_length]
    have hE_le := S.select_length_le s (freshQueryWord (selectorCopyRoot S s g) x N)
    have hs := S.select_length_le s (base++hole)
    have hM := S.select_length_le midEntry (mid x)
    rw [hlen,hnc] at hE_le
    rw [hec,List.length_append] at hs
    rw [hmidK,hmidL] at hM
    dsimp only [E,D,e,M] at *
    omega
  have hAc (i : Fin (M+(E-D))) : patched (A i) = x (A i) :=
    selectorPatchRoots_fresh A (x ∘ A) ref (selectorTargetFreshRoot_injective _ _ _ _) i
  have hDE : D ≤ E := by
    have hh := S.select_length_le midEntry (mid x)
    rw [hmidK,hmidL] at hh
    dsimp only [D,E,M] at *
    omega
  have hbase (i : SelectorCopyRoots) (hi : i ∈ selectorCopyQueries S s g base) : x i = patched i := by
    have H := selectorCopyCylinder_agrees S s g base x ref hx href i hi
    change x i = selectorPatchRoots A (x ∘ A) ref i
    rw [selectorPatchRoots_base A (x ∘ A) ref i]
    · exact H
    · intro j hj
      have hU := selectorCopyQueries_append_subset S s g base hole hi
      have hnot := selectorExitFreshRoot_unread S s g (base++hole) R (g a) L D E m
        hlag.le (by omega) hDE hec (by rw [List.length_append,← hcut,hec])
        (j.castAdd (L+m))
      have heq : selectorExitFreshRoot R (g a) L D E m (j.castAdd (L+m)) = i := by
        simpa only [selectorExitFreshRoot,Fin.addCases_left,A] using hj
      apply hnot
      rw [heq]
      exact hU
  have hmid : mid x = mid patched := by
    apply selectorMiddleWord_agrees S s midEntry g base a R L D (N-t) hlag hspace hflat hbc
      x patched hbase
    · intro i hi
      simpa only [A,selectorTargetFreshRoot,Fin.addCases_left] using
        (hAc ((⟨i,hi⟩ : Fin M).castAdd (E-D))).symm
    · intro i hi
      have hi' : i < E-D := by rw [← hD]; exact hi
      simpa only [A,selectorTargetFreshRoot,Fin.addCases_right] using
        (hAc ((⟨i,hi'⟩ : Fin (E-D)).natAdd M)).symm
    · exact hmidK
  have htarget :
      prefixList (fun i => tape (N+i)) m =
        selectorCopiedWord S endEntry u (fun i => v (i.natAdd (M+(E-D)))) := by
    have H := selectorCopyWord_append_boundary S s g x N m
    dsimp only at H
    rw [hnc,hns,← freshQueryTape_word (selectorCopyRoot S s g) x (N+m),prefix_add,
      freshQueryTape_word (selectorCopyRoot S s g) x N] at H
    have ht := List.append_cancel_left H
    rw [ht]
    have H := selectorCopiedTargetWord_eq S endEntry g (R-g a) R E L m x hm
      (fun i hi => by
        have H := selectorZone_target_odd_eq g a R L (by omega) hflat ⟨i,hi⟩
        exact Sum.inl.inj H)
    rw [H]
    apply congrArg (selectorCopiedWord S endEntry u)
    funext i
    change x (selectorTargetFreshRoot R E L m i) =
      x (Fin.addCases (selectorTargetFreshRoot e D M (E-D)) (selectorTargetFreshRoot R E L m)
        (i.natAdd (M+(E-D))))
    rw [Fin.addCases_right]
  rw [htarget,show prefixList tape N = (base++hole)++mid x from
    (freshQueryTape_word (selectorCopyRoot S s g) x N).trans hN,hmid]
  rw [← List.append_assoc,← List.append_assoc]
  have hreplay :
      selectorExitPastReplay S midEntry g initial base ref R (g a) L t N (fun i => v (i.castAdd (L+m))) =
        ((initial++base)++List.replicate (t-base.length) 0)++mid patched := by
    simp only [selectorExitPastReplay,v,Function.comp_def,selectorExitFreshRoot,
      Fin.addCases_left,mid,patched,A,e,M,D,E]
  rw [hreplay]
  apply blockTrace_replace_hole G state pos
  · simp only [List.length_replicate,hcut,Nat.add_sub_cancel_left]
  · intro i j hj hlo
    have hlen : (selectorCopiedWord S endEntry u (fun i => v (i.natAdd (M+(E-D))))).length = m :=
      selectorCausalWord_length S endEntry _ _ _
    rw [hlen] at hlo
    simpa only [List.length_append,Nat.add_assoc,← hcut] using hmiss i j hj hlo

end
end Agafonov.Algthermo.Heads
