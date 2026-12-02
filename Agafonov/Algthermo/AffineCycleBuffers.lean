import Agafonov.Algthermo.AffineCycleClock
import Mathlib.Data.Fintype.Pi

/-!
# Finite buffers for affine positional cycles

A slower head uses a buffer indexed relative to its cycle displacement.
All heads of the same positive displacement receive the same fresh word.
A head of full displacement reads the leader buffer or a letter available
by its current microstep. A stationary head receives no fresh coordinates.
-/

namespace Agafonov.Algthermo

open scoped BigOperators

noncomputable section

/-- The finite positional data needed by a single cycle. The offset bound
for slower heads and the causal leader bound hold even in the first cycle. -/
structure AffineCycleSchedule (k m L : ℕ) where
  stride : Fin k → ℕ
  offset : Fin L → Fin k → ℕ
  stride_le : ∀ i, stride i ≤ L
  offset_lt : ∀ u i, offset u i < m + 1 + stride i
  causal : ∀ u i, offset u i ≤ m + u.val

/-- Every autonomous clock has a schedule with exact affine addresses
throughout the subsequent cycles. -/
theorem exists_affineCycleSchedule {b t q k : ℕ}
    (G : MultiheadGambler (Fin b) (Fin t) (Fin q) k) :
    ∃ m L : ℕ, 0 < L ∧ ∃ S : AffineCycleSchedule k m L,
      ∀ (v : ℕ) (u : Fin L) (i : Fin k),
        G.position (m + v * L + u.val) i = v * S.stride i + S.offset u i := by
  obtain ⟨m,L,hL,_hbound,d,hd,_hclock,hpos⟩ :=
    exists_affine_cycle_positions G
  have hend (i : Fin k) :
      G.position (m+L) i = G.position m i + d i := by
    simpa only [Nat.add_zero, Nat.one_mul] using hpos i 0 1
  let S : AffineCycleSchedule k m L :=
    { stride := d
      offset := fun u i => G.position (m+u.val) i
      stride_le := hd
      offset_lt := by
        intro u i
        have hu := u.isLt
        have hmono : G.position (m+u.val) i ≤ G.position (m+L) i :=
          G.position_mono i (show m+u.val ≤ m+L by omega)
        have hbase : G.position m i ≤ m := G.position_le m i
        calc
          G.position (m+u.val) i ≤ G.position (m+L) i := hmono
          _ = G.position m i + d i := hend i
          _ < m + 1 + d i := by omega
      causal := fun u i => G.position_le (m+u.val) i }
  refine ⟨m,L,hL,S,?_⟩
  intro v u i
  change G.position (m+v*L+u.val) i =
    v*d i+G.position (m+u.val) i
  calc
    _ = G.position (m+u.val+v*L) i :=
      congrArg (fun n => G.position n i) (by omega)
    _ = G.position (m+u.val) i+v*d i := hpos i u.val v
    _ = _ := Nat.add_comm _ _

/-- Concatenate a finite history with the next fresh interval. -/
def affineCycleWindow {A : Type*} {C D : ℕ}
    (old : Fin C → A) (fresh : Fin D → A) (j : Fin (C+D)) : A :=
  if h : j.val < C then old ⟨j.val,h⟩
  else fresh ⟨j.val-C,by have hj := j.isLt; omega⟩

/-- The concatenated history and fresh interval have the exact tape value. -/
theorem affineCycleWindow_tape {A : Type*} {C D : ℕ}
    (x : ℕ → A) (base : ℕ) (j : Fin (C+D)) :
    affineCycleWindow
      (fun p : Fin C => x (base+p.val))
      (fun p : Fin D => x (base+C+p.val)) j =
        x (base+j.val) := by
  unfold affineCycleWindow
  split
  · rfl
  next h =>
    change x (base+C+(j.val-C)) = x (base+j.val)
    have hC : C ≤ j.val := Nat.le_of_not_gt h
    exact congrArg x (by omega)

/-- Retain the same number of cells after advancing by the fresh length. -/
def affineCycleShift {A : Type*} {C D : ℕ}
    (old : Fin C → A) (fresh : Fin D → A) (j : Fin C) : A :=
  affineCycleWindow old fresh ⟨D+j.val,by have hj := j.isLt; omega⟩

/-- Sliding the finite memory advances its base by exactly the fresh length. -/
theorem affineCycleShift_tape {A : Type*} {C D : ℕ}
    (x : ℕ → A) (base : ℕ) (j : Fin C) :
    affineCycleShift
      (fun p : Fin C => x (base+p.val))
      (fun p : Fin D => x (base+C+p.val)) j =
        x (base+D+j.val) := by
  calc
    _ = x (base+(D+j.val)) :=
      affineCycleWindow_tape (C:=C) (D:=D) x base _
    _ = _ := congrArg x (Nat.add_assoc base D j.val).symm

/-- The positive displacements strictly below the leader displacement. -/
def affineCycleSlowSlopes {k m L : ℕ}
    (S : AffineCycleSchedule k m L) : Finset ℕ :=
  ((Finset.univ : Finset (Fin k)).image S.stride).filter
    (fun a => 0 < a ∧ a < L)

/-- A slower head includes the stationary case, which has an empty fresh word. -/
abbrev AffineCycleSlowHead {k m L : ℕ}
    (S : AffineCycleSchedule k m L) :=
  {i : Fin k // S.stride i < L}

/-- One fresh word per distinct positive slower displacement. -/
abbrev AffineCycleSideCode {k m L : ℕ} (b : ℕ)
    (S : AffineCycleSchedule k m L) :=
  (a : ↥(affineCycleSlowSlopes S)) → Fin a.val → Fin b

/-- The finite old leader and slower-head histories. Repeated histories
are permitted in the memory, but fresh letters are shared by slope. -/
abbrev AffineCycleMemory {k m L : ℕ} (b : ℕ)
    (S : AffineCycleSchedule k m L) :=
  (Fin m → Fin b) × (AffineCycleSlowHead S → Fin (m+1) → Fin b)

/-- The fresh word seen by a particular slower head. The default branch
makes the decoder total, including an empty stationary interval. -/
def affineCycleSideFor {b k m L : ℕ} (S : AffineCycleSchedule k m L)
    (blank : Fin b) (z : AffineCycleSideCode b S)
    (i : AffineCycleSlowHead S) : Fin (S.stride i.val) → Fin b :=
  if h : S.stride i.val ∈ affineCycleSlowSlopes S then
    z ⟨S.stride i.val,h⟩
  else fun _ => blank

/-- The fresh slower words of the actual tape. -/
def affineCycleSideWord {b k m L : ℕ} (S : AffineCycleSchedule k m L)
    (x : ℕ → Fin b) (v : ℕ) : AffineCycleSideCode b S :=
  fun a j => x (v*a.val+(m+1)+j.val)

/-- The actual leader word of a cycle. -/
def affineCycleLeaderWord {b : ℕ} (x : ℕ → Fin b)
    (m L v : ℕ) : Fin L → Fin b :=
  fun j => x (v*L+m+j.val)

/-- Old histories at the beginning of an actual cycle. -/
def affineCycleMemoryAt {b k m L : ℕ} (S : AffineCycleSchedule k m L)
    (x : ℕ → Fin b) (v : ℕ) : AffineCycleMemory b S :=
  (fun j => x (v*L+j.val),
    fun i j => x (v*S.stride i.val+j.val))

/-- Every nonempty slower fresh interval is obtained from its shared code.
The empty interval case needs no separate letter or symbol. -/
theorem affineCycleSideFor_tape {b k m L : ℕ}
    (S : AffineCycleSchedule k m L) (blank : Fin b)
    (x : ℕ → Fin b) (v : ℕ) (i : AffineCycleSlowHead S) :
    affineCycleSideFor S blank (affineCycleSideWord S x v) i =
      (fun j => x (v*S.stride i.val+(m+1)+j.val)) := by
  funext j
  have hpos : 0 < S.stride i.val := (Nat.zero_le j.val).trans_lt j.isLt
  have hmem : S.stride i.val ∈ affineCycleSlowSlopes S := by
    unfold affineCycleSlowSlopes
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨i.val,Finset.mem_univ _,rfl⟩,
        hpos,i.property⟩
  unfold affineCycleSideFor
  rw [dif_pos hmem]
  rfl

/-- Update both kinds of history using exactly one cycle of fresh letters. -/
def affineCycleMemoryNext {b k m L : ℕ}
    (S : AffineCycleSchedule k m L) (blank : Fin b)
    (M : AffineCycleMemory b S) (z : AffineCycleSideCode b S)
    (w : Fin L → Fin b) : AffineCycleMemory b S :=
  (affineCycleShift M.1 w,
    fun i => affineCycleShift (M.2 i) (affineCycleSideFor S blank z i))

/-- The total finite buffer update is exact on the actual tape. -/
theorem affineCycleMemoryNext_tape {b k m L : ℕ}
    (S : AffineCycleSchedule k m L) (blank : Fin b)
    (x : ℕ → Fin b) (v : ℕ) :
    affineCycleMemoryNext S blank (affineCycleMemoryAt S x v)
      (affineCycleSideWord S x v) (affineCycleLeaderWord x m L v) =
        affineCycleMemoryAt S x (v+1) := by
  apply Prod.ext
  · funext j
    change affineCycleShift
        (fun p : Fin m => x (v*L+p.val))
        (fun p : Fin L => x (v*L+m+p.val)) j =
      x ((v+1)*L+j.val)
    exact (affineCycleShift_tape (D:=L) x (v*L) j).trans
      (congrArg x (by rw [Nat.succ_mul]))
  · funext i j
    change affineCycleShift
        (fun p : Fin (m+1) => x (v*S.stride i.val+p.val))
        (affineCycleSideFor S blank (affineCycleSideWord S x v) i) j =
      x ((v+1)*S.stride i.val+j.val)
    rw [affineCycleSideFor_tape S blank x v i]
    exact (affineCycleShift_tape (D:=S.stride i.val) x (v*S.stride i.val) j).trans
      (congrArg x (by rw [Nat.succ_mul]))

/-- Decode every trailing observation at a microstep. For full-speed
heads, only the old leader memory, already read letters, and the current
letter are consulted. In particular the decoder never needs a future
leader letter. -/
def affineCycleRead {b k m L : ℕ}
    (S : AffineCycleSchedule k m L) (blank : Fin b)
    (M : AffineCycleMemory b S) (z : AffineCycleSideCode b S)
    (u : Fin L) (seen : Fin L → Fin b) (a : Fin b) (i : Fin k) : Fin b :=
  if hs : S.stride i < L then
    affineCycleWindow (M.2 ⟨i,hs⟩)
      (affineCycleSideFor S blank z ⟨i,hs⟩)
      ⟨S.offset u i,S.offset_lt u i⟩
  else if hb : S.offset u i < m then M.1 ⟨S.offset u i,hb⟩
  else if S.offset u i = m+u.val then a
  else seen ⟨S.offset u i-m,by
    have H := S.causal u i
    have hu := u.isLt
    omega⟩

/-- The finite causal decoder reproduces every actual trailing symbol,
given agreement of the stored leader letters strictly before this step. -/
theorem affineCycleRead_tape {b k m L : ℕ}
    (S : AffineCycleSchedule k m L) (blank : Fin b)
    (x : ℕ → Fin b) (v : ℕ) (u : Fin L) (seen : Fin L → Fin b)
    (hseen : ∀ j : Fin L, j.val < u.val →
      seen j = affineCycleLeaderWord x m L v j) (i : Fin k) :
    affineCycleRead S blank (affineCycleMemoryAt S x v)
      (affineCycleSideWord S x v) u seen
      (affineCycleLeaderWord x m L v u) i =
        x (v*S.stride i+S.offset u i) := by
  unfold affineCycleRead
  split
  next hs =>
    change affineCycleWindow
        (fun j : Fin (m+1) => x (v*S.stride i+j.val))
        (affineCycleSideFor S blank (affineCycleSideWord S x v) ⟨i,hs⟩)
        ⟨S.offset u i,S.offset_lt u i⟩ =
      x (v*S.stride i+S.offset u i)
    rw [affineCycleSideFor_tape S blank x v ⟨i,hs⟩]
    exact affineCycleWindow_tape (C:=m+1) (D:=S.stride i) x (v*S.stride i) _
  next hs =>
    have hd : S.stride i = L := by
      have H := S.stride_le i
      omega
    have haddr : x (v*S.stride i+S.offset u i) =
        x (v*L+S.offset u i) := by rw [hd]
    rw [haddr]
    split
    · rfl
    next hb =>
      split
      next he =>
        change x (v*L+m+u.val) = x (v*L+S.offset u i)
        exact congrArg x (by omega)
      next he =>
        have hlt : S.offset u i-m < u.val := by
          have H := S.causal u i
          omega
        let j : Fin L := ⟨S.offset u i-m,hlt.trans u.isLt⟩
        change seen j = x (v*L+S.offset u i)
        rw [hseen j hlt]
        change x (v*L+m+(S.offset u i-m)) = x (v*L+S.offset u i)
        exact congrArg x (by omega)

end
end Agafonov.Algthermo

#print axioms Agafonov.Algthermo.exists_affineCycleSchedule
#print axioms Agafonov.Algthermo.affineCycleWindow_tape
#print axioms Agafonov.Algthermo.affineCycleShift_tape
#print axioms Agafonov.Algthermo.affineCycleSideFor_tape
#print axioms Agafonov.Algthermo.affineCycleMemoryNext_tape
#print axioms Agafonov.Algthermo.affineCycleRead_tape
