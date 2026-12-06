module
public import Agafonov.Closing.Holzer3.CompleteProjectionSymbols
@[expose] public section

/-!
# An on-demand reader for a projected input

Holzer (2002), Lemma 7 and Corollary 9. Numeric head registers retain
length and simulated head positions across the arithmetic calls and
actual-input observation for each projected symbol.
-/

namespace Agafonov.Closing.Holzer3

open Agafonov.Holzer Agafonov.Holzer.Logspace

section Layout

variable (k a b : ℕ)

/-- User registers are length, address and tag, k virtual positions,
and the two disjoint blocks for the arithmetic calls. -/
abbrev completeRegisters := 3+k+a+b

/-- The first numeric register stores the actual input length. -/
def completeN : Fin (completeRegisters k a b) := ⟨0,by unfold completeRegisters; omega⟩
/-- The address register stores the marked physical tape cell of a selected literal. -/
def completeAddr : Fin (completeRegisters k a b) := ⟨1,by unfold completeRegisters; omega⟩
/-- The tag register identifies a marker, constant, positive or negative literal. -/
def completeTag : Fin (completeRegisters k a b) := ⟨2,by unfold completeRegisters; omega⟩
/-- Assign a distinct numerical register to each simulated input head. -/
def completePos (i : Fin k) : Fin (completeRegisters k a b) :=
  ⟨3+i.val,by unfold completeRegisters; omega⟩
/-- Private work-register block for the numerical address program. -/
def completeBlockA (j : Fin a) : Fin (completeRegisters k a b) :=
  ⟨3+k+j.val,by unfold completeRegisters; omega⟩
/-- Private work-register block for the finite-tag program. -/
def completeBlockB (j : Fin b) : Fin (completeRegisters k a b) :=
  ⟨3+k+a+j.val,by unfold completeRegisters; omega⟩

/-- The two input arguments for a symbol read are the actual length and chosen virtual address. -/
def completeSrc (i : Fin k) : Fin 2 → Fin (completeRegisters k a b) :=
  ![completeN k a b, completePos k a b i]

/-- The number of physical digit heads, including the additional length-sweep head. -/
def completeHeads (d : ℕ) := (completeRegisters k a b+2)*(d+1)+1

/-- The concrete pairwise-disjoint radix-register file of the simulator. -/
def completeLayout (d : ℕ) : UniformRegLayout (completeHeads k a b d) (d+1)
    (completeRegisters k a b+2) := concreteLayout _ _

/-- Only the persistent simulation registers must agree across a read. -/
def completeCoreEq (u v : Fin (completeRegisters k a b) → ℕ) : Prop :=
  u (completeN k a b) = v (completeN k a b) ∧
    ∀ i, u (completePos k a b i) = v (completePos k a b i)

/-- A register state agrees with itself on all persistent registers. -/
theorem completeCoreEq_refl (u : Fin (completeRegisters k a b) → ℕ) :
    completeCoreEq k a b u u := ⟨rfl,fun _ => rfl⟩

/-- Agreement of persistent registers is transitive across consecutive reads. -/
theorem completeCoreEq_trans {u v z : Fin (completeRegisters k a b) → ℕ}
    (h : completeCoreEq k a b u v) (h' : completeCoreEq k a b v z) :
    completeCoreEq k a b u z := ⟨h.1.trans h'.1,fun i => (h.2 i).trans (h'.2 i)⟩

/-- Different simulated heads use different position registers. -/
theorem completePos_inj : Function.Injective (completePos k a b) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change 3+i.val = 3+j.val at he
  omega

private theorem completeBlockA_inj : Function.Injective (completeBlockA k a b) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change 3+k+i.val = 3+k+j.val at he
  omega

private theorem completeBlockB_inj : Function.Injective (completeBlockB k a b) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  change 3+k+a+i.val = 3+k+a+j.val at he
  omega

/-- Every persistent register precedes the first callee block. -/
theorem completeSrc_lt (i : Fin k) (j : Fin 2) : (completeSrc k a b i j).val < 3+k := by
  fin_cases j
  · change 0 < 3+k
    omega
  · change 3+i.val < 3+k
    have := i.isLt
    omega

/-- Every position register is disjoint from the actual-length register. -/
theorem completePos_ne_N (i : Fin k) : completePos k a b i ≠ completeN k a b := by
  intro h
  have he := congrArg Fin.val h
  change 3+i.val = 0 at he
  omega

private theorem completeSrc_ne_A (i : Fin k) (j : Fin 2) (l : Fin a) :
    completeSrc k a b i j ≠ completeBlockA k a b l := by
  intro h
  have ht := completeSrc_lt k a b i j
  rw [h] at ht
  change 3+k+l.val < 3+k at ht
  omega
private theorem completeSrc_ne_B (i : Fin k) (j : Fin 2) (l : Fin b) :
    completeSrc k a b i j ≠ completeBlockB k a b l := by
  intro h
  have ht := completeSrc_lt k a b i j
  rw [h] at ht
  change 3+k+a+l.val < 3+k at ht
  omega

private theorem completeDstA_ne_A (j : Fin a) : completeAddr k a b ≠ completeBlockA k a b j := by
  intro h
  have he := congrArg Fin.val h
  change 1 = 3+k+j.val at he
  omega
private theorem completeDstB_ne_B (j : Fin b) : completeTag k a b ≠ completeBlockB k a b j := by
  intro h
  have he := congrArg Fin.val h
  change 2 = 3+k+a+j.val at he
  omega

private theorem complete_preserveA {s t : Fin (completeRegisters k a b) → ℕ}
    (h : ∀ j, j ≠ completeAddr k a b → (∀ l, completeBlockA k a b l ≠ j) → t j = s j) :
    completeCoreEq k a b t s := by
  constructor
  · apply h
    · intro he
      have hh := congrArg Fin.val he
      change 0 = 1 at hh
      omega
    · intro l he
      have hh := congrArg Fin.val he
      change 3+k+l.val = 0 at hh
      omega
  · intro i
    apply h
    · intro he
      have hh := congrArg Fin.val he
      change 3+i.val = 1 at hh
      omega
    · intro l he
      have hh := congrArg Fin.val he
      change 3+k+l.val = 3+i.val at hh
      have := i.isLt
      omega

private theorem complete_preserveB {s t : Fin (completeRegisters k a b) → ℕ}
    (h : ∀ j, j ≠ completeTag k a b → (∀ l, completeBlockB k a b l ≠ j) → t j = s j) :
    completeCoreEq k a b t s := by
  constructor
  · apply h
    · intro he
      have hh := congrArg Fin.val he
      change 0 = 2 at hh
      omega
    · intro l he
      have hh := congrArg Fin.val he
      change 3+k+a+l.val = 0 at hh
      omega
  · intro i
    apply h
    · intro he
      have hh := congrArg Fin.val he
      change 3+i.val = 2 at hh
      omega
    · intro l he
      have hh := congrArg Fin.val he
      change 3+k+a+l.val = 3+i.val at hh
      have := i.isLt
      omega

private theorem complete_preserveTag {s t : Fin (completeRegisters k a b) → ℕ}
    (h : ∀ j, j ≠ completeTag k a b → t j = s j) : completeCoreEq k a b t s :=
  complete_preserveB k a b (fun j hj _ => h j hj)

private theorem complete_preserveAddr {s t : Fin (completeRegisters k a b) → ℕ}
    (h : ∀ j, j ≠ completeTag k a b → (∀ l, completeBlockB k a b l ≠ j) → t j = s j) :
    t (completeAddr k a b) = s (completeAddr k a b) := by
  apply h
  · intro he
    have hh := congrArg Fin.val he
    change 1 = 2 at hh
    omega
  · intro l he
    have hh := congrArg Fin.val he
    change 3+k+a+l.val = 1 at hh
    omega

private theorem completeArgs (s : Fin (completeRegisters k a b) → ℕ) (i : Fin k) :
    (fun j => s (completeSrc k a b i j)) =
      ![s (completeN k a b),s (completePos k a b i)] := by
  funext j
  fin_cases j <;> rfl

end Layout

section Read

variable {m : ℕ → ℕ} {ell : ℕ → ℕ → ℕ}
variable (PA : RProg 2 (fun z => completeLiteralAddress ell (z 0) (z 1)))
  (PT : RProg 2 (fun z => completeLiteralTag m ell (z 0) (z 1)))
variable (k d : ℕ)

/-- On-demand evaluation of the symbol at simulated head i. -/
def completeReadSymbol (i : Fin k) : HeadProg (completeHeads k PA.m PT.m d) InputSymbol :=
  let L := completeLayout k PA.m PT.m d
  let A := completeAddr k PA.m PT.m
  let T := completeTag k PA.m PT.m
  let src := completeSrc k PA.m PT.m i
  headSeq ((PA.call (completeBlockA k PA.m PT.m) src A).compile L)
    (headSeq ((PT.call (completeBlockB k PA.m PT.m) src T).compile L)
      (headBind (completeReadAddress L A) fun v =>
        headBind (completeReadTag L T 5) fun t => .ret (completeTaggedSymbol t.val v)))

/-- The symbol reader is a deterministic structured head program. -/
theorem completeReadSymbol_det (i : Fin k) : HeadDet (completeReadSymbol PA PT k d i) := by
  unfold completeReadSymbol
  exact headSeq_det (RCmd.compile_det _ _) (headSeq_det (RCmd.compile_det _ _)
    (HeadDet.bind (completeReadAddress_det _ _) (fun _ =>
      HeadDet.bind (completeReadTag_det _ _ _) (fun _ => HeadDet.ret _))))

/-- Reading a virtual symbol returns its exact value and preserves the
length and all simulated head positions. -/
theorem completeReadSymbol_returns (i : Fin k) (w : List Bool)
    (s : Fin (completeRegisters k PA.m PT.m) → ℕ)
    (p : HeadPos (completeHeads k PA.m PT.m d) w.length)
    (hp : RInv (completeLayout k PA.m PT.m d) p s)
    (hn : s (completeN k PA.m PT.m) = w.length)
    (hpos : s (completePos k PA.m PT.m i) ≤ m w.length+1)
    (hC1 : rCap ![w.length,s (completePos k PA.m PT.m i)] PA.d ≤ headCap w.length (d+1))
    (hC2 : rCap ![w.length,s (completePos k PA.m PT.m i)] PT.d ≤ headCap w.length (d+1))
    (hv : ∀ n j, j<m n → ∃ l, holzerDecodeLiteral n (ell n j) = some l)
    (hb : ∀ n j, ell n j ≤ 2*n+1) :
    TransferReturns w (completeReadSymbol PA PT k d i) p (fun v q =>
      v = uniformPaddedRead (completeProjectionWord m ell w) (s (completePos k PA.m PT.m i)) ∧
      ∃ t, RInv (completeLayout k PA.m PT.m d) q t ∧ completeCoreEq k PA.m PT.m t s) := by
  let A := completeAddr k PA.m PT.m
  let T := completeTag k PA.m PT.m
  let src := completeSrc k PA.m PT.m i
  let L := completeLayout k PA.m PT.m d
  have hargs : (fun j => s (src j)) = ![w.length,s (completePos k PA.m PT.m i)] := by
    rw [completeArgs,hn]
  unfold completeReadSymbol
  refine transfer_returns_bind (completeCall_returns L PA _ (completeBlockA_inj _ _ _)
    src A (completeSrc_ne_A _ _ _ i) (completeDstA_ne_A _ _ _) w s p hp (by rw [hargs]; exact hC1)) ?_
  rintro _ u ⟨s1,hu,hA,hframeA⟩
  have hcore1 := complete_preserveA _ _ _ hframeA
  have hargs1 : (fun j => s1 (src j)) = ![w.length,s (completePos k PA.m PT.m i)] := by
    rw [completeArgs,hcore1.1,hcore1.2 i,hn]
  refine transfer_returns_bind (completeCall_returns L PT _ (completeBlockB_inj _ _ _)
    src T (completeSrc_ne_B _ _ _ i) (completeDstB_ne_B _ _ _) w s1 u hu (by rw [hargs1]; exact hC2)) ?_
  rintro _ v ⟨s2,hv2,hT,hframeB⟩
  have hcore2 := completeCoreEq_trans _ _ _ (complete_preserveB _ _ _ hframeB) hcore1
  have ha : s2 A = completeLiteralAddress ell w.length (s (completePos k PA.m PT.m i)) := by
    rw [complete_preserveAddr _ _ _ hframeB,hA,hargs]
    rfl
  have ht : s2 T = completeLiteralTag m ell w.length (s (completePos k PA.m PT.m i)) := by
    rw [hT,hargs1]
    rfl
  have har := completeLiteralAddress_bound ell hb w.length (s (completePos k PA.m PT.m i))
  have htag := completeLiteralTag_bound m ell w.length (s (completePos k PA.m PT.m i))
  refine transfer_returns_bind (completeReadAddress_returns L A w s2 v hv2 (by omega)) ?_
  intro a' v' ha'
  obtain ⟨heq,ha'⟩ := ha'
  subst v'
  refine transfer_returns_bind (completeReadTag_returns L T w 5 s2 v hv2 (by omega)) ?_
  rintro t z ⟨hval,s3,hz,hfr⟩
  refine transfer_returns_ret ⟨?_,s3,hz,completeCoreEq_trans _ _ _ (complete_preserveTag _ _ _ hfr) hcore2⟩
  rw [hval,ht,ha',ha]
  exact completeLiteralSymbol_correct m ell w _ hpos hv

/-- Prepare a virtual observation while leaving the physical address in its
register. No actual input symbol is consumed; the caller may read that
cell at a stationary fragment exit. -/
def completePrepareRead (i : Fin k) : HeadProg (completeHeads k PA.m PT.m d) (Fin 6) :=
  let L := completeLayout k PA.m PT.m d
  let A := completeAddr k PA.m PT.m
  let T := completeTag k PA.m PT.m
  let src := completeSrc k PA.m PT.m i
  headSeq ((PA.call (completeBlockA k PA.m PT.m) src A).compile L)
    (headSeq ((PT.call (completeBlockB k PA.m PT.m) src T).compile L)
      (completeReadTag L T 5))

/-- Preparing an observation is deterministic independently of actual data. -/
theorem completePrepareRead_det (i : Fin k) : HeadDet (completePrepareRead PA PT k d i) := by
  unfold completePrepareRead
  exact headSeq_det (RCmd.compile_det _ _) (headSeq_det (RCmd.compile_det _ _)
    (completeReadTag_det _ _ _))

/-- A prepared observation returns its exact finite tag and leaves
its physical address, length and simulated positions in registers. -/
theorem completePrepareRead_returns (i : Fin k) (w : List Bool)
    (s : Fin (completeRegisters k PA.m PT.m) → ℕ)
    (p : HeadPos (completeHeads k PA.m PT.m d) w.length)
    (hp : RInv (completeLayout k PA.m PT.m d) p s)
    (hn : s (completeN k PA.m PT.m) = w.length)
    (hC1 : rCap ![w.length,s (completePos k PA.m PT.m i)] PA.d ≤ headCap w.length (d+1))
    (hC2 : rCap ![w.length,s (completePos k PA.m PT.m i)] PT.d ≤ headCap w.length (d+1)) :
    TransferReturns w (completePrepareRead PA PT k d i) p (fun v q =>
      v.val=completeLiteralTag m ell w.length (s (completePos k PA.m PT.m i)) ∧
      ∃ t, RInv (completeLayout k PA.m PT.m d) q t ∧ completeCoreEq k PA.m PT.m t s ∧
        t (completeAddr k PA.m PT.m)=completeLiteralAddress ell w.length (s (completePos k PA.m PT.m i))) := by
  let A := completeAddr k PA.m PT.m
  let T := completeTag k PA.m PT.m
  let src := completeSrc k PA.m PT.m i
  let L := completeLayout k PA.m PT.m d
  have hargs : (fun j => s (src j)) = ![w.length,s (completePos k PA.m PT.m i)] := by
    rw [completeArgs,hn]
  unfold completePrepareRead
  refine transfer_returns_bind (completeCall_returns L PA _ (completeBlockA_inj _ _ _)
    src A (completeSrc_ne_A _ _ _ i) (completeDstA_ne_A _ _ _) w s p hp (by rw [hargs]; exact hC1)) ?_
  rintro _ u ⟨s1,hu,hA,hframeA⟩
  have hcore1 := complete_preserveA _ _ _ hframeA
  have hargs1 : (fun j => s1 (src j)) = ![w.length,s (completePos k PA.m PT.m i)] := by
    rw [completeArgs,hcore1.1,hcore1.2 i,hn]
  refine transfer_returns_bind (completeCall_returns L PT _ (completeBlockB_inj _ _ _)
    src T (completeSrc_ne_B _ _ _ i) (completeDstB_ne_B _ _ _) w s1 u hu (by rw [hargs1]; exact hC2)) ?_
  rintro _ v ⟨s2,hv2,hT,hframeB⟩
  have hcore2 := completeCoreEq_trans _ _ _ (complete_preserveB _ _ _ hframeB) hcore1
  have ha : s2 A = completeLiteralAddress ell w.length (s (completePos k PA.m PT.m i)) := by
    rw [complete_preserveAddr _ _ _ hframeB,hA,hargs]
    rfl
  have ht : s2 T = completeLiteralTag m ell w.length (s (completePos k PA.m PT.m i)) := by
    rw [hT,hargs1]
    rfl
  have htag := completeLiteralTag_bound m ell w.length (s (completePos k PA.m PT.m i))
  refine transfer_returns_weaken (completeReadTag_returns L T w 5 s2 v hv2 (by omega)) ?_
  rintro t z ⟨hval,s3,hz,hframe⟩
  refine ⟨hval.trans ht,s3,hz,completeCoreEq_trans _ _ _ (complete_preserveTag _ _ _ hframe) hcore2,?_⟩
  have hne : A≠T := by
    intro h
    have hval := congrArg Fin.val h
    change 1=2 at hval
    omega
  exact (hframe A hne).trans ha

end Read

end Agafonov.Closing.Holzer3
