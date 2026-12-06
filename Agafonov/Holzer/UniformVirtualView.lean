module
public import Agafonov.Holzer.UniformVirtualRound
@[expose] public section

/-!
# Disjoint layouts for virtual input readers

Holzer (2002), Lemma 7. A simulated position is stored in a fixed
radix register. Reading one virtual symbol copies that register into
the callback address register, uses the callback, and leaves its spare
register zero.
-/

namespace Agafonov.Holzer

/-- A fixed physical layout for the simulated positions and one callback.
Every simulated position register is disjoint from the callback's
address, spare, and parameter registers, and from its touched heads. -/
structure UniformVirtualViewLayout (K d m n : ℕ)
    (S : UniformVirtualWord m) where
  callback : UniformVirtualCallback K d m S
  positions : Fin n → HeadReg K d
  positionApart : ∀ i j, i ≠ j →
    HeadRegApart (positions i) (positions j)
  positionAddress : ∀ i,
    HeadRegApart (positions i) callback.address
  positionSpare : ∀ i,
    HeadRegApart (positions i) callback.spare
  positionParameters : ∀ i j,
    HeadRegApart (positions i) (callback.parameters.reg j)
  addressSpare : HeadRegApart callback.address callback.spare
  addressParameters : ∀ j,
    HeadRegApart callback.address (callback.parameters.reg j)
  spareParameters : ∀ j,
    HeadRegApart callback.spare (callback.parameters.reg j)
  positionFresh : ∀ i t, positions i t ∉ callback.touched

/-- All physical digit heads used by the simulated positions. -/
def uniformVirtualPositionHeads
    {K d m n : ℕ} {S : UniformVirtualWord m}
    (L : UniformVirtualViewLayout K d m n S) : Set (Fin K) :=
  {h | ∃ i t, L.positions i t = h}

/-- Heads whose final positions may differ during a virtual read. -/
def uniformVirtualViewTouched
    {K d m n : ℕ} {S : UniformVirtualWord m}
    (L : UniformVirtualViewLayout K d m n S) : Set (Fin K) :=
  L.callback.touched ∪ uniformVirtualPositionHeads L

/-- The copy triple for reading one simulated head. -/
def uniformVirtualReadTriple
    {K d m n : ℕ} {S : UniformVirtualWord m}
    (L : UniformVirtualViewLayout K d m n S) (i : Fin n) :
    UniformRegTriple K d :=
  ⟨L.positions i, L.callback.address, L.callback.spare,
    L.positionAddress i, L.positionSpare i, L.addressSpare⟩

/-- Read one virtual position by copying it to the callback address
register and then executing the callback. -/
def uniformVirtualReadAt
    {K d m n : ℕ} {S : UniformVirtualWord m}
    (L : UniformVirtualViewLayout K d m n S) (i : Fin n) :
    HeadProg K (HolzerTapeSym Bool) :=
  headSeq (uniformCopy (uniformVirtualReadTriple L i)) L.callback.program

/-- A register is unchanged when all its digit heads are outside a
framed set. -/
private theorem uniformVirtualRegValue_frame
    {K d N : ℕ} (R : HeadReg K d) {A : Set (Fin K)}
    {p q : HeadPos K N}
    (hfresh : ∀ j, R j ∉ A) (hframe : HeadFrame A p q) :
    headRegValue R p = headRegValue R q := by
  unfold headRegValue
  apply Finset.sum_congr rfl
  intro j _
  rw [hframe (R j) (hfresh j)]

/-- One callback invocation can be started from every in-range simulated
position when its spare register is zero. -/
private theorem uniformVirtualReadAt_witness
    {K d m n : ℕ} {S : UniformVirtualWord m}
    (L : UniformVirtualViewLayout K d m n S) (i : Fin n)
    (w : List Bool) (p : HeadPos K w.length)
    (hspare : headRegValue L.callback.spare p = 0)
    (hbound : headRegValue (L.positions i) p ≤
      S.length w (L.callback.parameters.values p) + 1) :
    ∃ u v,
      HeadExec w (uniformCopy (uniformVirtualReadTriple L i)) p () u ∧
      HeadExec w L.callback.program u
        (S.symbol w (L.callback.parameters.values p)
          (headRegValue (L.positions i) p)) v := by
  let T := uniformVirtualReadTriple L i
  have hcapX : headRegValue T.x p < headCap w.length d :=
    headRegValue_bound T.x p
  have hcapZ : headRegValue T.z p < headCap w.length d :=
    headRegValue_bound T.z p
  have hcapZero : 0 < headCap w.length d := by
    omega
  obtain ⟨u, hframeCopy, hxCopy, hyCopy, hzCopy⟩ :=
    uniformTriple_exists T p (headRegValue T.x p)
      (headRegValue T.x p) 0 hcapX hcapX hcapZero
  have hcopy : HeadExec w (uniformCopy T) p () u :=
    (uniformCopy_iff T w p u hspare).mpr
      ⟨hframeCopy, hxCopy, hyCopy, hzCopy⟩
  have hcopyPost := (uniformCopy_iff T w p u hspare).mp hcopy
  have hparameters : L.callback.parameters.values u =
      L.callback.parameters.values p := by
    funext j
    have hfresh : ∀ t, L.callback.parameters.reg j t ∉ T.heads := by
      intro t ht
      change L.callback.parameters.reg j t ∈ headRegHeads T.x ∨
        L.callback.parameters.reg j t ∈ headRegHeads T.y ∨
        L.callback.parameters.reg j t ∈ headRegHeads T.z at ht
      rcases ht with hx | hy | hz
      · obtain ⟨r, hr⟩ := hx
        exact L.positionParameters i j r t hr
      · obtain ⟨r, hr⟩ := hy
        exact L.addressParameters j r t hr
      · obtain ⟨r, hr⟩ := hz
        exact L.spareParameters j r t hr
    have hv := uniformVirtualRegValue_frame
      (L.callback.parameters.reg j) hfresh hcopyPost.1
    exact hv.symm
  have hboundU :
      headRegValue T.x p ≤
        S.length w (L.callback.parameters.values u) + 1 := by
    rw [hparameters]
    exact hbound
  obtain ⟨v, hcallback⟩ := L.callback.total w u
    (headRegValue T.x p) hcopyPost.2.2.1 hboundU hcopyPost.2.2.2
  change HeadExec w L.callback.program u
    (S.symbol w (L.callback.parameters.values u)
      (headRegValue T.x p)) v at hcallback
  rw [hparameters] at hcallback
  exact ⟨u, v, hcopy, hcallback⟩

/-- The single-position reader is syntactically deterministic. -/
theorem uniformVirtualReadAt_det
    {K d m n : ℕ} {S : UniformVirtualWord m}
    (L : UniformVirtualViewLayout K d m n S) (i : Fin n) :
    HeadDet (uniformVirtualReadAt L i) :=
  headSeq_det (uniformCopy_det (uniformVirtualReadTriple L i))
    L.callback.deterministic

/-- The single-position reader has a successful execution and returns
the exact virtual symbol. -/
theorem uniformVirtualReadAt_total
    {K d m n : ℕ} {S : UniformVirtualWord m}
    (L : UniformVirtualViewLayout K d m n S) (i : Fin n)
    (w : List Bool) (p : HeadPos K w.length)
    (hspare : headRegValue L.callback.spare p = 0)
    (hbound : headRegValue (L.positions i) p ≤
      S.length w (L.callback.parameters.values p) + 1) :
    ∃ q, HeadExec w (uniformVirtualReadAt L i) p
      (S.symbol w (L.callback.parameters.values p)
        (headRegValue (L.positions i) p)) q := by
  obtain ⟨u, v, hcopy, hcallback⟩ :=
    uniformVirtualReadAt_witness L i w p hspare hbound
  refine ⟨v, ?_⟩
  change HeadExec w
    (headSeq (uniformCopy (uniformVirtualReadTriple L i))
      L.callback.program) p
      (S.symbol w (L.callback.parameters.values p)
        (headRegValue (L.positions i) p)) v
  exact (headExec_seq_iff w (uniformCopy (uniformVirtualReadTriple L i))
    L.callback.program p v
    (S.symbol w (L.callback.parameters.values p)
      (headRegValue (L.positions i) p))).mpr ⟨u, hcopy, hcallback⟩

/-- Every successful single-position read returns the specified virtual
symbol, independently of its endpoint. -/
theorem uniformVirtualReadAt_sound
    {K d m n : ℕ} {S : UniformVirtualWord m}
    (L : UniformVirtualViewLayout K d m n S) (i : Fin n)
    (w : List Bool) (p q : HeadPos K w.length)
    (hspare : headRegValue L.callback.spare p = 0)
    (hbound : headRegValue (L.positions i) p ≤
      S.length w (L.callback.parameters.values p) + 1)
    (s : HolzerTapeSym Bool)
    (h : HeadExec w (uniformVirtualReadAt L i) p s q) :
    s = S.symbol w (L.callback.parameters.values p)
      (headRegValue (L.positions i) p) := by
  obtain ⟨u, v, hcopy, hcallback⟩ :=
    uniformVirtualReadAt_witness L i w p hspare hbound
  obtain ⟨u', hcopy', hcallback'⟩ :=
    (headExec_seq_iff w (uniformCopy (uniformVirtualReadTriple L i))
      L.callback.program p q s).mp h
  have hsame := headExec_det_unique hcopy
    (uniformCopy_det (uniformVirtualReadTriple L i)) () u' hcopy'
  cases hsame.2
  have hresult := headExec_det_unique hcallback
    L.callback.deterministic s q hcallback'
  exact hresult.1.symm


end Agafonov.Holzer

