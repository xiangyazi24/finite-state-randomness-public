module
public import Agafonov.Closing.Holzer3.CompleteProjectionReader
@[expose] public section

/-!
# Read and movement rounds of a projected-input simulation

Holzer (2002), Lemma 7 and Corollary 9. The entire old view is read
before the simultaneous source action is interpreted. For ordinary
machines the sequential physical register updates realize precisely
that action at each simulation boundary.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer Agafonov.Holzer.Logspace

section Array

variable (k a b : ℕ)

/-- Independent register updates can be executed in index order.
The length and every other simulated position are unchanged until
that position's particular command is executed. -/
theorem completePositionCommands_run (C : ℕ)
    (cmd : Fin k → RCmd (completeRegisters k a b))
    (s : Fin (completeRegisters k a b) → ℕ) (old new : Fin k → ℕ)
    (hs : ∀ i, s (completePos k a b i) = old i)
    (hstep : ∀ i u, u (completePos k a b i) = old i →
      ∃ v, RRun C (cmd i) u v ∧ v (completePos k a b i) = new i ∧
        ∀ j, j ≠ completePos k a b i → v j = u j) :
    ∃ t, RRun C (rSeqOfFn k cmd) s t ∧ t (completeN k a b) = s (completeN k a b) ∧
      ∀ i, t (completePos k a b i) = new i := by
  let I := fun h (u : Fin (completeRegisters k a b) → ℕ) =>
    u (completeN k a b) = s (completeN k a b) ∧
      ∀ i, u (completePos k a b i) = if i.val<h then new i else old i
  have hI (i : Fin k) (u : Fin (completeRegisters k a b) → ℕ) (hu : I i.val u) :
      ∃ v, RRun C (cmd i) u v ∧ I (i.val+1) v := by
    have hi : u (completePos k a b i) = old i := by
      have h := hu.2 i
      simpa using h
    obtain ⟨v,hv,hvalue,hframe⟩ := hstep i u hi
    refine ⟨v,hv,?_,?_⟩
    · exact (hframe _ (Ne.symm (completePos_ne_N k a b i))).trans hu.1
    · intro j
      by_cases hji : j=i
      · subst j
        simpa using hvalue
      · rw [hframe _ (fun h => hji (completePos_inj k a b h)),hu.2]
        have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        by_cases hlt : j.val<i.val
        · simp [hlt,show j.val<i.val+1 by omega]
        · simp [hlt,show ¬j.val<i.val+1 by omega]
  have h0 : I 0 s := ⟨rfl,fun i => by simp [hs i]⟩
  obtain ⟨t,hr,ht⟩ := rSeqOfFn_run I k cmd hI s h0
  exact ⟨t,hr,ht.1,fun i => by simpa [i.isLt] using ht.2 i⟩

/-- Initialize every simulated head at cell one, also for empty input. -/
def completeSetPositions : RCmd (completeRegisters k a b) :=
  rSeqOfFn k (fun i => .seq (.clear (completePos k a b i)) (.inc (completePos k a b i)))

/-- Initialization sets every position to one while preserving the actual length. -/
theorem completeSetPositions_run (C : ℕ) (hC : 1<C)
    (s : Fin (completeRegisters k a b) → ℕ) :
    ∃ t, RRun C (completeSetPositions k a b) s t ∧
      t (completeN k a b) = s (completeN k a b) ∧ ∀ i, t (completePos k a b i) = 1 := by
  apply completePositionCommands_run k a b C _ s (fun i => s (completePos k a b i)) (fun _ => 1) (fun _ => rfl)
  intro i u _
  let j := completePos k a b i
  let v := uniformRegWrite u j 0
  let z := uniformRegWrite v j 1
  have hv : RRun C (.clear j) u v := .clear j u
  have hval : v j = 0 := uniformRegWrite_self _ _ _
  have hz : RRun C (.inc j) v z := by
    have h := RRun.inc j v (show v j+1<C by rw [hval]; exact hC)
    simpa only [hval,zero_add] using h
  refine ⟨z,RRun.seq hv hz,uniformRegWrite_self _ _ _,?_⟩
  intro l hl
  exact (uniformRegWrite_ne _ _ hl).trans (uniformRegWrite_ne _ _ hl)

/-- Numerical register updates for an action, executed after the old
symbols have all been sampled. -/
def completeMovePositions (mv : Fin k → HolzerDir) : RCmd (completeRegisters k a b) :=
  rSeqOfFn k (fun i => match mv i with
    | .left => .dec (completePos k a b i)
    | .stay => .skip
    | .right => .inc (completePos k a b i))

/-- Every legal source motion is implemented by bounded register updates, preserving length. -/
theorem completeMovePositions_run (C : ℕ) (mv : Fin k → HolzerDir)
    (s : Fin (completeRegisters k a b) → ℕ) (old new : Fin k → ℕ)
    (hs : ∀ i, s (completePos k a b i) = old i)
    (hmv : ∀ i, Int.ofNat (new i) = Int.ofNat (old i) + HolzerOffset (mv i))
    (hnew : ∀ i, new i < C) :
    ∃ t, RRun C (completeMovePositions k a b mv) s t ∧
      t (completeN k a b) = s (completeN k a b) ∧
      ∀ i, t (completePos k a b i) = new i := by
  apply completePositionCommands_run k a b C _ s old new hs
  intro i u hu
  let j := completePos k a b i
  change u j = old i at hu
  cases hm : mv i with
  | left =>
    have hi := hmv i
    rw [hm] at hi
    change Int.ofNat (new i) = Int.ofNat (old i) + (-1) at hi
    have hI : Int.ofNat (new i+1) = Int.ofNat (old i) := by
      calc
        _ = Int.ofNat (new i)+1 := Int.natCast_add (new i) 1
        _ = Int.ofNat (old i)+(-1)+1 := by rw [hi]
        _ = Int.ofNat (old i) := by simp
    have hNat := Int.ofNat.inj hI
    have hpos : 0 < u j := by omega
    have he : u j-1 = new i := by omega
    have hrun : RRun C (match mv i with | .left => .dec j | .stay => .skip | .right => .inc j)
        u (uniformRegWrite u j (u j-1)) := by rw [hm]; exact RRun.dec j u hpos
    refine ⟨uniformRegWrite u j (u j-1),?_,?_ ,?_⟩
    · simpa only [hm] using hrun
    · rw [uniformRegWrite_self,he]
    · intro l hl
      exact uniformRegWrite_ne _ _ hl
  | stay =>
    have hi := hmv i
    rw [hm] at hi
    change Int.ofNat (new i) = Int.ofNat (old i)+0 at hi
    have he := Int.ofNat.inj (hi.trans (Int.add_zero _))
    have hrun : RRun C (match mv i with | .left => .dec j | .stay => .skip | .right => .inc j) u u := by
      rw [hm]
      exact RRun.skip u
    refine ⟨u,?_,hu.trans he.symm,fun _ _ => rfl⟩
    simpa only [hm] using hrun
  | right =>
    have hi := hmv i
    rw [hm] at hi
    change Int.ofNat (new i) = Int.ofNat (old i)+1 at hi
    have hc : ((new i : ℕ) : ℤ) = (old i : ℤ)+1 := hi
    have he : u j+1 = new i := by omega
    have hcap : u j+1<C := by rw [he]; exact hnew i
    have hrun : RRun C (match mv i with | .left => .dec j | .stay => .skip | .right => .inc j)
        u (uniformRegWrite u j (u j+1)) := by rw [hm]; exact RRun.inc j u hcap
    refine ⟨uniformRegWrite u j (u j+1),?_,?_,?_⟩
    · simpa only [hm] using hrun
    · rw [uniformRegWrite_self,he]
    · intro l hl
      exact uniformRegWrite_ne _ _ hl

end Array

section View

variable {m : ℕ → ℕ} {ell : ℕ → ℕ → ℕ}
variable (PA : RProg 2 (fun z => completeLiteralAddress ell (z 0) (z 1)))
  (PT : RProg 2 (fun z => completeLiteralTag m ell (z 0) (z 1)))
variable (k d : ℕ)

/-- Collect all selected old observations in finite control. -/
def completeReadViewFrom : List (Fin k) → (Fin k → InputSymbol) →
    HeadProg (completeHeads k PA.m PT.m d) (Fin k → InputSymbol)
  | [], v => .ret v
  | i::is,v => headBind (completeReadSymbol PA PT k d i) fun a =>
      completeReadViewFrom is (Function.update v i a)

/-- Collecting a finite list of observations is deterministic. -/
theorem completeReadViewFrom_det (is : List (Fin k)) (v : Fin k → InputSymbol) :
    HeadDet (completeReadViewFrom PA PT k d is v) := by
  induction is generalizing v with
  | nil => exact HeadDet.ret _
  | cons i is ih => exact HeadDet.bind (completeReadSymbol_det PA PT k d i) (fun a => ih _)

/-- Reading a list of heads has the exact vector-valued postcondition,
even if the list contains repeated head indices. -/
theorem completeReadViewFrom_returns (w : List Bool)
    (hc : ∀ n p, p≤m n+1 → rCap ![n,p] PA.d ≤ headCap n (d+1) ∧
      rCap ![n,p] PT.d ≤ headCap n (d+1))
    (hv : ∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j) = some l)
    (hb : ∀ n j, ell n j≤2*n+1)
    (is : List (Fin k)) (v : Fin k → InputSymbol)
    (s : Fin (completeRegisters k PA.m PT.m) → ℕ)
    (p : HeadPos (completeHeads k PA.m PT.m d) w.length)
    (hp : RInv (completeLayout k PA.m PT.m d) p s)
    (hn : s (completeN k PA.m PT.m)=w.length)
    (hs : ∀ i, s (completePos k PA.m PT.m i)≤m w.length+1) :
    TransferReturns w (completeReadViewFrom PA PT k d is v) p (fun z q =>
      (∀ i, z i = if i∈is then uniformPaddedRead (completeProjectionWord m ell w)
          (s (completePos k PA.m PT.m i)) else v i) ∧
      ∃ t, RInv (completeLayout k PA.m PT.m d) q t ∧ completeCoreEq k PA.m PT.m t s) := by
  induction is generalizing v s p with
  | nil => exact transfer_returns_ret ⟨by simp,s,hp,completeCoreEq_refl _ _ _ s⟩
  | cons i is ih =>
    obtain ⟨h1,h2⟩ := hc w.length _ (hs i)
    unfold completeReadViewFrom
    refine transfer_returns_bind (completeReadSymbol_returns PA PT k d i w s p hp hn
      (hs i) h1 h2 hv hb) ?_
    rintro a q ⟨ha,t,ht,heq⟩
    have htn := heq.1.trans hn
    have htpos (j : Fin k) : t (completePos k PA.m PT.m j)≤m w.length+1 := by
      rw [heq.2 j]
      exact hs j
    refine transfer_returns_weaken (ih (Function.update v i a) t q ht htn htpos) ?_
    rintro z u ⟨hz,r,hr,heq'⟩
    refine ⟨?_,r,hr,completeCoreEq_trans _ _ _ heq' heq⟩
    intro j
    rw [hz,heq.2 j]
    by_cases hj : j∈is
    · simp [hj]
    · by_cases hji : j=i
      · subst j
        simp [hj,ha]
      · simp [hj,hji]

/-- Decode the marked-symbol alphabet into the ordinary machine view. -/
def completeUnmark : InputSymbol → HolzerTapeSym Bool
  | .leftEnd => .left
  | .bit b => .letter b
  | .rightEnd => .right

/-- Encoding and decoding a source tape symbol preserves the symbol. -/
@[simp] theorem completeUnmark_mark (s : HolzerTapeSym Bool) : completeUnmark (headMarkInput s)=s := by
  cases s <;> rfl

/-- All source head observations at the start of a macro round. -/
def completeReadView : HeadProg (completeHeads k PA.m PT.m d) (Fin k → InputSymbol) :=
  completeReadViewFrom PA PT k d (List.ofFn id) (fun _ => .leftEnd)

/-- The entire buffered observation routine is deterministic. -/
theorem completeReadView_det : HeadDet (completeReadView PA PT k d) := completeReadViewFrom_det ..

/-- The routine returns the exact simultaneous source view and preserves all persistent registers. -/
theorem completeReadView_returns (w : List Bool)
    (hc : ∀ n p, p≤m n+1 → rCap ![n,p] PA.d ≤ headCap n (d+1) ∧
      rCap ![n,p] PT.d ≤ headCap n (d+1))
    (hv : ∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j) = some l)
    (hb : ∀ n j, ell n j≤2*n+1) (q : ℕ)
    (c : HolzerConfig k q (completeProjectionWord m ell w).length)
    (s : Fin (completeRegisters k PA.m PT.m) → ℕ)
    (p : HeadPos (completeHeads k PA.m PT.m d) w.length)
    (hp : RInv (completeLayout k PA.m PT.m d) p s)
    (hn : s (completeN k PA.m PT.m)=w.length)
    (hs : ∀ i, s (completePos k PA.m PT.m i)=(c.pos i).val) :
    TransferReturns w (completeReadView PA PT k d) p (fun z u =>
      (fun i => completeUnmark (z i)) = HolzerObserve (completeProjectionWord m ell w) c ∧
      ∃ t, RInv (completeLayout k PA.m PT.m d) u t ∧ completeCoreEq k PA.m PT.m t s) := by
  have htpos (i : Fin k) : s (completePos k PA.m PT.m i) ≤ m w.length+1 := by
    rw [hs i]
    have hi := (c.pos i).isLt
    have hlen := completeProjectionWord_length m ell w
    omega
  refine transfer_returns_weaken (completeReadViewFrom_returns PA PT k d w hc hv hb
    (List.ofFn id) (fun _ => .leftEnd) s p hp hn htpos) ?_
  rintro z u ⟨hz,t,ht,heq⟩
  refine ⟨?_,t,ht,heq⟩
  funext i
  have hm : i∈List.ofFn (id : Fin k → Fin k) := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [hz,ite_eq_left hm,hs i]
  have hvmin : min (c.pos i).val ((completeProjectionWord m ell w).length+1)=(c.pos i).val := by
    have := (c.pos i).isLt
    omega
  have he : (⟨min (c.pos i).val ((completeProjectionWord m ell w).length+1),by omega⟩ :
      Fin ((completeProjectionWord m ell w).length+2)) = c.pos i := Fin.ext hvmin
  unfold uniformPaddedRead HolzerObserve
  rw [he,completeUnmark_mark]

end View

end Agafonov.Closing.Holzer3
