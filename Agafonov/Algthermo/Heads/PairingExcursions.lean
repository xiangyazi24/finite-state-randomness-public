module
public import Agafonov.Algthermo.Heads.PairingClock
@[expose] public section

/-!
# Excursions of the asynchronous pairing clock

Between successive synchronizations of the three-head separation
(§§3.1 and 7.1), equal fresh flags finish the next pair at once.
When the flags differ, the zero cursor holds and the other cursor
consumes a run of ones before its next zero.
-/

namespace Agafonov.Algthermo.Heads

/-- Starting the pairing clock at a reached pair of cursor addresses
is equivalent to shifting the two unread flag streams. -/
theorem pairingRun_shift (A B : ℕ → Fin 2) (n m : ℕ) :
    let p := pairingRun A B n
    let u := pairingRun (fun i => A (p.1+i)) (fun i => B (p.2.1+i)) m
    pairingRun A B (n+m) = (p.1+u.1,p.2.1+u.2.1,p.2.2+u.2.2) := by
  intro p
  induction m with
  | zero => simp [pairingRun,p]
  | succ m ih =>
    let u := pairingRun (fun i => A (p.1+i)) (fun i => B (p.2.1+i)) m
    change pairingRun A B (n+m) = (p.1+u.1,p.2.1+u.2.1,p.2.2+u.2.2) at ih
    simp only [pairingRun]
    change pairingRun A B (n.add m) = _ at ih
    rw [ih]
    let a := A (p.1+u.1)
    let b := B (p.2.1+u.2.1)
    change (p.1+u.1+(if a = b ∨ a = 1 then 1 else 0),
      p.2.1+u.2.1+(if a = b ∨ b = 1 then 1 else 0),
      p.2.2+u.2.2+(if a = b then 1 else 0)) =
      (p.1+(u.1+(if a = b ∨ a = 1 then 1 else 0)),
       p.2.1+(u.2.1+(if a = b ∨ b = 1 then 1 else 0)),
       p.2.2+(u.2.2+(if a = b then 1 else 0)))
    simp only [Nat.add_assoc]

private theorem pairingAdvance_ones (A B : ℕ → Fin 2) (m : ℕ)
    (hA : ∀ i < m, A i = 1) (hB : B 0 = 0) :
    pairingRun A B m = (m,0,0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hr := ih (fun i hi => hA i (hi.trans (Nat.lt_succ_self m)))
    rw [pairingRun,hr]
    change (m+(if A m = B 0 ∨ A m = 1 then 1 else 0),
      0+(if A m = B 0 ∨ B 0 = 1 then 1 else 0),
      0+(if A m = B 0 then 1 else 0)) = _
    norm_num [hA m (Nat.lt_succ_self m),hB]

/-- A run of ones against a held zero is a complete excursion
until the first zero after the run. -/
theorem pairingExcursion_first (A B : ℕ → Fin 2) (m : ℕ)
    (hA : ∀ i < m, A i = 1) (hA0 : A m = 0) (hB : B 0 = 0) :
    (∀ i < m, ¬ pairingSync A B i) ∧ pairingSync A B m ∧
      pairingRun A B (m+1) = (m+1,1,1) := by
  have hb (i : ℕ) (hi : i ≤ m) : pairingRun A B i = (i,0,0) :=
    pairingAdvance_ones A B i (fun j hj => hA j (hj.trans_le hi)) hB
  have hs : pairingSync A B m := by
    unfold pairingSync
    rw [hb m le_rfl]
    exact hA0.trans hB.symm
  refine ⟨?_,hs,?_⟩
  · intro i hi
    unfold pairingSync
    rw [hb i hi.le]
    simpa only [hA i hi,hB] using (show (1 : Fin 2) ≠ 0 by decide)
  · rw [pairingRun_sync A B m hs,hb m le_rfl]

/-- The symmetric excursion advances the second cursor through its
run and advances the first cursor only at the synchronization. -/
theorem pairingExcursion_second (A B : ℕ → Fin 2) (m : ℕ)
    (hB : ∀ i < m, B i = 1) (hB0 : B m = 0) (hA : A 0 = 0) :
    (∀ i < m, ¬ pairingSync A B i) ∧ pairingSync A B m ∧
      pairingRun A B (m+1) = (1,m+1,1) := by
  obtain ⟨h₁,h₂,h₃⟩ := pairingExcursion_first B A m hB hB0 hA
  have he (i : ℕ) : pairingSync A B i ↔ pairingSync B A i := by
    unfold pairingSync
    rw [pairingRun_swap B A]
    exact eq_comm
  refine ⟨fun i hi hs => h₁ i hi ((he i).mp hs),(he m).mpr h₂,?_⟩
  rw [pairingRun_swap A B] at h₃
  have h := congrArg (fun p : ℕ × ℕ × ℕ => (p.2.1,p.1,p.2.2)) h₃
  simpa only [Prod.eta] using h

end Agafonov.Algthermo.Heads
