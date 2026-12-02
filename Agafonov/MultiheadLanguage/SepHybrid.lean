import Agafonov.MultiheadLanguage.SepLowerPairs
import Mathlib.Data.List.OfFn

/-!
# Excluding hybrid separated-run witnesses

Ďuriš, Královič and Pardubská, *Tight hierarchy of data-independent
multi-head automata*, Journal of Computer and System Sciences 114
(2020), Theorem 17. The two nonblank runs in a separated-run witness
are its maximal nonblank prefixes, so a word with different payloads
in those runs cannot have the required equal-run decomposition.
-/

namespace Agafonov.MultiheadLanguage

private theorem sep_append_left_cancel {α : Type} (xs : List α) :
    ∀ ys zs : List α, xs ++ ys = xs ++ zs → ys = zs := by
  induction xs with
  | nil =>
      intro ys zs h
      change ys = zs at h
      exact h
  | cons x xs ih =>
      intro ys zs h
      change x :: (xs ++ ys) = x :: (xs ++ zs) at h
      exact ih ys zs (List.cons.inj h).2

/-- Equal lists cannot have different initial runs of a fixed letter
when the lists immediately following those runs start with another
letter. -/
private theorem sep_replicate_prefix_cancel {α : Type} (blank : α) :
    ∀ (m n : ℕ) (x y : α) (xs ys : List α),
      x ≠ blank → y ≠ blank →
      List.replicate m blank ++ (x :: xs) =
        List.replicate n blank ++ (y :: ys) →
      m = n ∧ (x :: xs) = (y :: ys) := by
  intro m
  induction m with
  | zero =>
      intro n x y xs ys hx hy heq
      cases n with
      | zero =>
          change x :: xs = y :: ys at heq
          exact ⟨rfl, heq⟩
      | succ n =>
          change x :: xs = blank :: (List.replicate n blank ++ (y :: ys)) at heq
          have hxy := (List.cons.inj heq).1
          exact False.elim (hx hxy)
  | succ m ih =>
      intro n x y xs ys hx hy heq
      cases n with
      | zero =>
          change blank :: (List.replicate m blank ++ (x :: xs)) = y :: ys at heq
          have hxy := (List.cons.inj heq).1
          exact False.elim (hy hxy.symm)
      | succ n =>
          change blank :: (List.replicate m blank ++ (x :: xs)) =
            blank :: (List.replicate n blank ++ (y :: ys)) at heq
          have htail := (List.cons.inj heq).2
          obtain ⟨hmn, hxy⟩ := ih n x y xs ys hx hy htail
          exact ⟨by omega, hxy⟩

/-- A nonblank prefix is determined by the complete list if the
remaining suffix is empty or begins with a blank. -/
private theorem sep_nonblank_prefix_eq {α : Type} (blank : α) :
    ∀ (xs ys zs ws : List α),
      (∀ x, x ∈ xs → x ≠ blank) →
      (∀ x, x ∈ ys → x ≠ blank) →
      (zs = [] ∨ ∃ zs', zs = blank :: zs') →
      (ws = [] ∨ ∃ ws', ws = blank :: ws') →
      xs ++ zs = ys ++ ws →
      xs = ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys zs ws hxs hys hzs hws heq
      cases ys with
      | nil =>
          rfl
      | cons y ys =>
          rcases hzs with hzs | ⟨zs', hzs⟩
          · subst zs
            simp at heq
          · subst zs
            change blank :: zs' = y :: (ys ++ ws) at heq
            have hhead := (List.cons.inj heq).1
            exact False.elim (hys y (by simp) hhead.symm)
  | cons x xs ih =>
      intro ys zs ws hxs hys hzs hws heq
      cases ys with
      | nil =>
          rcases hws with hws | ⟨ws', hws⟩
          · subst ws
            simp at heq
          · subst ws
            change x :: (xs ++ zs) = blank :: ws' at heq
            have hhead := (List.cons.inj heq).1
            exact False.elim (hxs x (by simp) hhead)
      | cons y ys =>
          change x :: (xs ++ zs) = y :: (ys ++ ws) at heq
          have hhead := (List.cons.inj heq).1
          have htail := (List.cons.inj heq).2
          subst y
          have hxs' : ∀ z, z ∈ xs → z ≠ blank := by
            intro z hz
            exact hxs z (by simp [hz])
          have hys' : ∀ z, z ∈ ys → z ≠ blank := by
            intro z hz
            exact hys z (by simp [hz])
          exact congrArg (fun t => x :: t)
            (ih ys zs ws hxs' hys' hzs hws htail)

/-- A positive repetition of the blank begins with a blank. -/
private theorem sep_replicate_blank_cons_of_pos (n : ℕ) (hn : 0 < n) :
    ∃ xs, List.replicate n (2 : Fin 3) = 2 :: xs := by
  cases n with
  | zero =>
      omega
  | succ n =>
      exact ⟨List.replicate n 2, rfl⟩

/-- A repetition of the blank is empty or begins with a blank. -/
private theorem sep_replicate_blank_empty_or_cons (n : ℕ) :
    List.replicate n (2 : Fin 3) = [] ∨
      ∃ xs : List (Fin 3), List.replicate n (2 : Fin 3) = 2 :: xs := by
  cases n with
  | zero =>
      exact Or.inl rfl
  | succ n =>
      exact Or.inr ⟨List.replicate n 2, rfl⟩

private theorem sepLetter_injective : Function.Injective sepLetter := by
  intro b c h
  cases b <;> cases c <;> simp [sepLetter] at h ⊢

/-- The finite bit encoding used by the two runs is injective. -/
private theorem sepBits_injective {d : ℕ} :
    Function.Injective (@sepBits d) := by
  intro u v h
  change List.ofFn (fun i : Fin d => sepLetter (u i)) =
    List.ofFn (fun i : Fin d => sepLetter (v i)) at h
  have hfun := List.ofFn_injective h
  funext i
  exact sepLetter_injective (congrFun hfun i)

/-- Theorem 17, hybrid exclusion: the word whose two binary runs differ
is not in the language of equal separated binary runs. -/
theorem sepWord_hybrid_not_mem (h d a : ℕ) (hd : 0 < d)
    (ha : a < sepPairCount h) (u v : Fin d → Bool) (huv : u ≠ v) :
    sepWord h d a u v ∉ langSep := by
  intro hmem
  rcases hmem with ⟨i, j, l, run, hrun_ne, hrun_bin, hj, hword⟩
  let L := sepLeftStart d a
  let G := sepGapLength h d a
  let T := sepTailLength h d a
  have hbitsU_ne : sepBits u ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [sepBits_length] at hlen
    simp at hlen
    omega
  have hbitsV_ne : sepBits v ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [sepBits_length] at hlen
    simp at hlen
    omega
  cases hbitsU : sepBits u with
  | nil =>
      exact hbitsU_ne hbitsU
  | cons x xs =>
      cases hrun : run with
      | nil =>
          exact hrun_ne hrun
      | cons y ys =>
          have hx : x ≠ (2 : Fin 3) :=
            sepBits_no_blank u x (by simp [hbitsU])
          have hy : y ≠ (2 : Fin 3) :=
            hrun_bin y (by simp [hrun])
          have hflat := hword
          simp only [sepWord, sepPrefix, sepSuffix, List.append_assoc] at hflat
          rw [hbitsU, hrun] at hflat
          change
            List.replicate L (2 : Fin 3) ++
              (x :: (xs ++
                (List.replicate G 2 ++ (sepBits v ++ List.replicate T 2)))) =
            List.replicate i 2 ++
              (y :: (ys ++
                (List.replicate j 2 ++ ((y :: ys) ++ List.replicate l 2))))
            at hflat
          have hfirst := sep_replicate_prefix_cancel (2 : Fin 3) L i x y
            (xs ++ (List.replicate G 2 ++ (sepBits v ++ List.replicate T 2)))
            (ys ++ (List.replicate j 2 ++ ((y :: ys) ++ List.replicate l 2)))
            hx hy hflat
          have hRuns :
              sepBits u ++ (List.replicate G 2 ++
                (sepBits v ++ List.replicate T 2)) =
              run ++ (List.replicate j 2 ++ (run ++ List.replicate l 2)) := by
            rw [hbitsU, hrun]
            change
              x :: (xs ++ (List.replicate G 2 ++
                (sepBits v ++ List.replicate T 2))) =
              y :: (ys ++ (List.replicate j 2 ++
                ((y :: ys) ++ List.replicate l 2)))
            exact hfirst.2
          have hgapStarts :
              ∃ rest, List.replicate G (2 : Fin 3) ++
                (sepBits v ++ List.replicate T 2) = 2 :: rest := by
            obtain ⟨g, hg⟩ :=
              sep_replicate_blank_cons_of_pos G (by
                dsimp [G]
                exact sepGapLength_pos h d a hd ha)
            exact ⟨g ++ (sepBits v ++ List.replicate T 2), by
              rw [hg]
              rfl⟩
          have hjStarts :
              ∃ rest, List.replicate j (2 : Fin 3) ++
                (run ++ List.replicate l 2) = 2 :: rest := by
            obtain ⟨g, hg⟩ :=
              sep_replicate_blank_cons_of_pos j (by omega)
            exact ⟨g ++ (run ++ List.replicate l 2), by
              rw [hg]
              rfl⟩
          have hRunU : sepBits u = run :=
            sep_nonblank_prefix_eq (2 : Fin 3)
              (sepBits u) run
              (List.replicate G 2 ++ (sepBits v ++ List.replicate T 2))
              (List.replicate j 2 ++ (run ++ List.replicate l 2))
              (sepBits_no_blank u) hrun_bin
              (Or.inr hgapStarts) (Or.inr hjStarts) hRuns
          have hRuns' := hRuns
          rw [← hRunU] at hRuns'
          have hmiddle := sep_append_left_cancel (sepBits u)
            (List.replicate G 2 ++ (sepBits v ++ List.replicate T 2))
            (List.replicate j 2 ++ (sepBits u ++ List.replicate l 2)) hRuns'
          cases hbitsV : sepBits v with
          | nil =>
              exact hbitsV_ne hbitsV
          | cons z zs =>
              have hz : z ≠ (2 : Fin 3) :=
                sepBits_no_blank v z (by simp [hbitsV])
              rw [hbitsV, hbitsU] at hmiddle
              change
                List.replicate G (2 : Fin 3) ++
                  (z :: (zs ++ List.replicate T 2)) =
                List.replicate j 2 ++
                  (x :: (xs ++ List.replicate l 2)) at hmiddle
              have hfinalSuffix :=
                (sep_replicate_prefix_cancel (2 : Fin 3) G j z x
                  (zs ++ List.replicate T 2)
                  (xs ++ List.replicate l 2) hz hx hmiddle).2
              have hRunsV :
                  sepBits v ++ List.replicate T 2 =
                    sepBits u ++ List.replicate l 2 := by
                rw [hbitsV, hbitsU]
                change z :: (zs ++ List.replicate T 2) =
                  x :: (xs ++ List.replicate l 2)
                exact hfinalSuffix
              have hRunV : sepBits v = sepBits u :=
                sep_nonblank_prefix_eq (2 : Fin 3)
                  (sepBits v) (sepBits u)
                  (List.replicate T 2) (List.replicate l 2)
                  (sepBits_no_blank v) (sepBits_no_blank u)
                  (sep_replicate_blank_empty_or_cons T)
                  (sep_replicate_blank_empty_or_cons l) hRunsV
              exact huv (sepBits_injective hRunV.symm)

#print axioms Agafonov.MultiheadLanguage.sepWord_hybrid_not_mem

end Agafonov.MultiheadLanguage

