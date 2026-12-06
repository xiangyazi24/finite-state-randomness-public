module
public import Agafonov.Holzer.UniformSeek
public import Agafonov.Holzer.UniformRegToIndexed
@[expose] public section

/-!
# The initialisation and step fragments of a stream machine

Holzer (2002), Theorem 8. Two head programs on a fixed register file: the
initialisation measures the input length into a register and clears the
counter; the step evaluates two register programs on the length and the
counter, increments the counter, moves the reading head to the addressed
cell and returns the finite label computed by the second program.
-/

namespace Agafonov.Holzer

local notation "V" => headRegValue
local notation "H" => headRegHeads

section Registers

variable (a b : ℕ)

/-- Register of the input length. -/
def sN : Fin (5 + a + b) := ⟨0, by omega⟩
/-- Register of the step counter. -/
def sCnt : Fin (5 + a + b) := ⟨1, by omega⟩
/-- Register of the address. -/
def sAddr : Fin (5 + a + b) := ⟨2, by omega⟩
/-- Register of the dispatched label. -/
def sInfo : Fin (5 + a + b) := ⟨3, by omega⟩
/-- Spare register for the seek. -/
def sY : Fin (5 + a + b) := ⟨4, by omega⟩
/-- First callee block. -/
def blkOne : Fin a → Fin (5 + a + b) := fun j => ⟨5 + j.val, by have := j.isLt; omega⟩
/-- Second callee block. -/
def blkTwo : Fin b → Fin (5 + a + b) := fun j => ⟨5 + a + j.val, by have := j.isLt; omega⟩
/-- The argument registers of both calls. -/
def srcPair : Fin 2 → Fin (5 + a + b) := ![sN a b, sCnt a b]

theorem blkOne_inj : Function.Injective (blkOne a b) := by
  intro i j h
  have h' := congrArg Fin.val h
  exact Fin.ext (by simpa [blkOne] using h')

theorem blkTwo_inj : Function.Injective (blkTwo a b) := by
  intro i j h
  have h' := congrArg Fin.val h
  exact Fin.ext (by simpa [blkTwo] using h')

theorem srcPair_lt : ∀ i, (srcPair a b i).val < 2 := by
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · show 0 < 2
    omega
  · show 1 < 2
    omega

theorem blkOne_val (j : Fin a) : (blkOne a b j).val = 5 + j.val := rfl

theorem blkTwo_val (j : Fin b) : (blkTwo a b j).val = 5 + a + j.val := rfl

end Registers

theorem rCap_two_ge (n t dd : ℕ) : n + t + 5 ≤ rCap ![n, t] dd := by
  have h := rBase_le_rCap (![n, t] : Fin 2 → ℕ) dd
  have h2 : rBase (![n, t] : Fin 2 → ℕ) = n + t + 5 := by
    simp [rBase, holzerIndexNorm, List.ofFn_succ]
    omega
  omega

section Command

variable {g1 g2 : (Fin 2 → ℕ) → ℕ}

/-- Two calls and an increment of the counter. -/
def stepCmd (P1 : RProg 2 g1) (P2 : RProg 2 g2) : RCmd (5 + P1.m + P2.m) :=
  .seq (P1.call (blkOne P1.m P2.m) (srcPair P1.m P2.m) (sAddr P1.m P2.m))
    (.seq (P2.call (blkTwo P1.m P2.m) (srcPair P1.m P2.m) (sInfo P1.m P2.m))
      (.inc (sCnt P1.m P2.m)))

theorem stepCmd_run (P1 : RProg 2 g1) (P2 : RProg 2 g2) (C n t : ℕ)
    (hC1 : rCap ![n, t] P1.d ≤ C) (hC2 : rCap ![n, t] P2.d ≤ C)
    (s : Fin (5 + P1.m + P2.m) → ℕ) (hlt : ∀ j, s j < C)
    (hn : s (sN P1.m P2.m) = n) (ht : s (sCnt P1.m P2.m) = t) :
    ∃ s', RRun C (stepCmd P1 P2) s s' ∧ s' (sN P1.m P2.m) = n ∧
      s' (sCnt P1.m P2.m) = t + 1 ∧ s' (sAddr P1.m P2.m) = g1 ![n, t] ∧
      s' (sInfo P1.m P2.m) = g2 ![n, t] := by
  have hargs : ∀ s' : Fin (5 + P1.m + P2.m) → ℕ, s' (sN P1.m P2.m) = n →
      s' (sCnt P1.m P2.m) = t → ∀ i, s' (srcPair P1.m P2.m i) = (![n, t] : Fin 2 → ℕ) i := by
    intro s' h1 h2
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact h1
    · exact h2
  have hsN : ∀ l, blkOne P1.m P2.m l ≠ sN P1.m P2.m := by
    intro l h
    have := congrArg Fin.val h
    simp [blkOne, sN] at this
  have hsC : ∀ l, blkOne P1.m P2.m l ≠ sCnt P1.m P2.m := by
    intro l h
    have := congrArg Fin.val h
    simp [blkOne, sCnt] at this
    omega
  have hsA : ∀ l, blkOne P1.m P2.m l ≠ sAddr P1.m P2.m := by
    intro l h
    have := congrArg Fin.val h
    simp [blkOne, sAddr] at this
    omega
  have hsN2 : ∀ l, blkTwo P1.m P2.m l ≠ sN P1.m P2.m := by
    intro l h
    have := congrArg Fin.val h
    simp [blkTwo, sN] at this
  have hsC2 : ∀ l, blkTwo P1.m P2.m l ≠ sCnt P1.m P2.m := by
    intro l h
    have := congrArg Fin.val h
    simp [blkTwo, sCnt] at this
    omega
  have hsA2 : ∀ l, blkTwo P1.m P2.m l ≠ sAddr P1.m P2.m := by
    intro l h
    have := congrArg Fin.val h
    simp [blkTwo, sAddr] at this
    omega
  have hsI2 : ∀ l, blkTwo P1.m P2.m l ≠ sInfo P1.m P2.m := by
    intro l h
    have := congrArg Fin.val h
    simp [blkTwo, sInfo] at this
    omega
  have hne1 : ∀ i l, srcPair P1.m P2.m i ≠ blkOne P1.m P2.m l := by
    intro i l h
    have h1 := srcPair_lt P1.m P2.m i
    have h2 := congrArg Fin.val h
    rw [blkOne_val] at h2
    omega
  have hne2 : ∀ i l, srcPair P1.m P2.m i ≠ blkTwo P1.m P2.m l := by
    intro i l h
    have h1 := srcPair_lt P1.m P2.m i
    have h2 := congrArg Fin.val h
    rw [blkTwo_val] at h2
    omega
  have hd1 : ∀ l, sAddr P1.m P2.m ≠ blkOne P1.m P2.m l := fun l h => hsA l h.symm
  have hd2 : ∀ l, sInfo P1.m P2.m ≠ blkTwo P1.m P2.m l := fun l h => hsI2 l h.symm
  have hNA : sN P1.m P2.m ≠ sAddr P1.m P2.m := by
    intro h
    have := congrArg Fin.val h
    simp [sN, sAddr] at this
  have hCA : sCnt P1.m P2.m ≠ sAddr P1.m P2.m := by
    intro h
    have := congrArg Fin.val h
    simp [sCnt, sAddr] at this
  have hNI : sN P1.m P2.m ≠ sInfo P1.m P2.m := by
    intro h
    have := congrArg Fin.val h
    simp [sN, sInfo] at this
  have hCI : sCnt P1.m P2.m ≠ sInfo P1.m P2.m := by
    intro h
    have := congrArg Fin.val h
    simp [sCnt, sInfo] at this
  have hAI : sAddr P1.m P2.m ≠ sInfo P1.m P2.m := by
    intro h
    have := congrArg Fin.val h
    simp [sAddr, sInfo] at this
  have hCN : sCnt P1.m P2.m ≠ sN P1.m P2.m := by
    intro h
    have := congrArg Fin.val h
    simp [sCnt, sN] at this
  obtain ⟨s1, r1, v1, f1, l1⟩ := P1.call_run (blkOne P1.m P2.m)
    (blkOne_inj _ _) (srcPair P1.m P2.m) (sAddr P1.m P2.m) hne1 hd1 C ![n, t] hC1 s hlt
    (hargs s hn ht)
  have e1N : s1 (sN P1.m P2.m) = n := (f1 _ hNA hsN).trans hn
  have e1C : s1 (sCnt P1.m P2.m) = t := (f1 _ hCA hsC).trans ht
  obtain ⟨s2, r2, v2, f2, l2⟩ := P2.call_run (blkTwo P1.m P2.m)
    (blkTwo_inj _ _) (srcPair P1.m P2.m) (sInfo P1.m P2.m) hne2 hd2 C ![n, t] hC2 s1 l1
    (hargs s1 e1N e1C)
  have e2N : s2 (sN P1.m P2.m) = n := (f2 _ hNI hsN2).trans e1N
  have e2C : s2 (sCnt P1.m P2.m) = t := (f2 _ hCI hsC2).trans e1C
  have e2A : s2 (sAddr P1.m P2.m) = g1 ![n, t] := (f2 _ hAI hsA2).trans v1
  have hbound := rCap_two_ge n t P1.d
  have hinc : s2 (sCnt P1.m P2.m) + 1 < C := by omega
  refine ⟨uniformRegWrite s2 (sCnt P1.m P2.m) (s2 (sCnt P1.m P2.m) + 1),
    RRun.seq r1 (RRun.seq r2 (RRun.inc _ _ hinc)), ?_, ?_, ?_, ?_⟩
  · simp [uniformRegWrite, hCN.symm, e2N]
  · simp [uniformRegWrite, e2C]
  · simp [uniformRegWrite, hCA.symm, e2A]
  · simp [uniformRegWrite, hCI.symm, v2]

end Command

section Layouts

variable (a b d : ℕ)

/-- The concrete register file. -/
def fLay : UniformRegLayout ((5 + a + b + 2) * d + 1) d (5 + a + b + 2) :=
  concreteLayout (5 + a + b + 2) d

/-- The seek triple: address, spare, zero scratch. -/
def fSeekSigma : Fin 3 → Fin (5 + a + b + 2) :=
  ![rI (sAddr a b), rI (sY a b), rZ (5 + a + b)]

theorem fSeekSigma_inj : Function.Injective (fSeekSigma a b) := by
  intro i j h
  have h' := congrArg Fin.val h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; simp [fSeekSigma, rI, rZ, sAddr, sY] at h')
  all_goals omega

/-- The seek layout. -/
def fSeek : UniformInputLayout ((5 + a + b + 2) * d + 1) d 3 :=
  concreteInput (d := d) (fSeekSigma a b) (fSeekSigma_inj a b)

/-- The length layout. -/
def fLen : UniformInputLayout ((5 + a + b + 2) * d + 1) d 1 :=
  concreteInput (d := d) (fun _ => rI (sN a b)) (fun _ _ _ => Subsingleton.elim _ _)

theorem concreteReg_ne_readHead {M d : ℕ} (i : Fin M) (t : Fin d) :
    (concreteReg M d i) t ≠ (⟨M * d, Nat.lt_succ_self _⟩ : Fin (M * d + 1)) := by
  intro h
  have h' : i.val * d + t.val = M * d := congrArg Fin.val h
  have h2 : (i.val + 1) * d ≤ M * d :=
    Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at h2
  have := t.isLt
  omega

theorem seek_frame_value {M d n : ℕ} (σ : Fin 3 → Fin M) (hσ : Function.Injective σ)
    (g : Fin M) (hg : ∀ j, g ≠ σ j) {p q : HeadPos (M * d + 1) n}
    (hf : HeadFrame ((uniformReadTriple (concreteInput (d := d) σ hσ)).heads ∪
      {(concreteInput (d := d) σ hσ).readHead}) p q) :
    V ((concreteLayout M d).reg g) q = V ((concreteLayout M d).reg g) p := by
  refine value_of_frame hf (fun t ht => ?_)
  rcases ht with (ht | ht | ht) | ht
  · obtain ⟨s, hs⟩ := ht
    exact (concreteLayout M d).apart g (σ 0) (hg 0) t s hs.symm
  · obtain ⟨s, hs⟩ := ht
    exact (concreteLayout M d).apart g (σ 1) (hg 1) t s hs.symm
  · obtain ⟨s, hs⟩ := ht
    exact (concreteLayout M d).apart g (σ 2) (hg 2) t s hs.symm
  · exact concreteReg_ne_readHead g t ht

theorem fSeek_ne (g : Fin (5 + a + b + 2)) (h2 : g.val ≠ 2) (h4 : g.val ≠ 4)
    (h5 : g.val ≠ 5 + a + b) : ∀ j, g ≠ fSeekSigma a b j := by
  intro j h
  have h' := congrArg Fin.val h
  fin_cases j <;> simp [fSeekSigma, rI, rZ, sAddr, sY] at h' <;> omega

theorem readHead_not_mem (M d : ℕ) :
    (⟨M * d, Nat.lt_succ_self _⟩ : Fin (M * d + 1)) ∉ (concreteLayout M d).heads := by
  intro h
  obtain ⟨j, hj⟩ := h
  obtain ⟨t, ht⟩ := hj
  exact concreteReg_ne_readHead j t ht

end Layouts

theorem fin_ne_of_val {m : ℕ} {x y : Fin m} (h : x.val ≠ y.val) : x ≠ y :=
  fun e => h (congrArg Fin.val e)

section Programs

variable (a b d N : ℕ)

/-- The invariant of the register file between fragments (Holzer, Theorem 8). -/
def FInv (w : List Bool) (p : HeadPos ((5 + a + b + 2) * d + 1) w.length) (t : ℕ) :
    Prop :=
  V ((fLay a b d).reg (rI (sN a b))) p = w.length ∧
    V ((fLay a b d).reg (rI (sCnt a b))) p = t ∧
    V ((fLay a b d).reg (rZ (5 + a + b))) p = 0

/-- The initialisation fragment (Holzer, Theorem 8). -/
def fInit : HeadProg ((5 + a + b + 2) * d + 1) (Fin (N + 1)) :=
  headSeq (uniformLength (fLen a b d))
    (headSeq (uniformClear ((fLay a b d).reg (rI (sCnt a b))))
      (headSeq (uniformClear ((fLay a b d).reg (rZ (5 + a + b)))) (.ret 0)))

theorem fInit_det : HeadDet (fInit a b d N) :=
  headSeq_det (uniformLength_det _)
    (headSeq_det (uniformClear_det _)
      (headSeq_det (uniformClear_det _) (HeadDet.ret _)))

theorem fInit_exists (w : List Bool) (p : HeadPos ((5 + a + b + 2) * d + 1) w.length)
    (hcap : w.length < headCap w.length d) :
    ∃ q, HeadExec w (fInit a b d N) p 0 q ∧ FInv a b d w q 0 := by
  obtain ⟨q1, h1, -, hv1, -⟩ := uniformLength_exists (fLen a b d) w p hcap
  have hpos : 0 < headCap w.length d := by
    unfold headCap
    positivity
  obtain ⟨q2, hf2, hv2⟩ :=
    uniformRegValue_exists ((fLay a b d).reg (rI (sCnt a b))) q1 0 hpos
  obtain ⟨q3, hf3, hv3⟩ :=
    uniformRegValue_exists ((fLay a b d).reg (rZ (5 + a + b))) q2 0 hpos
  have hNC : sN a b ≠ sCnt a b := fin_ne_of_val (by simp [sN, sCnt])
  refine ⟨q3, ?_, ?_, ?_, hv3⟩
  · unfold fInit
    exact (headExec_seq_iff w _ _ p q3 _).mpr ⟨q1, h1,
      (headExec_seq_iff w _ _ q1 q3 _).mpr ⟨q2,
        (uniformClear_iff _ w q1 q2).mpr ⟨hf2, hv2⟩,
        (headExec_seq_iff w _ _ q2 q3 _).mpr ⟨q3,
          (uniformClear_iff _ w q2 q3).mpr ⟨hf3, hv3⟩, HeadExec.ret _ q3⟩⟩⟩
  · rw [value_of_apart (fLay a b d) (rI_ne_rZ _) hf3,
      value_of_apart (fLay a b d) (rI_ne hNC) hf2]
    exact hv1
  · rw [value_of_apart (fLay a b d) (rI_ne_rZ _) hf3]
    exact hv2

variable {g1 g2 : (Fin 2 → ℕ) → ℕ}

/-- The step fragment (Holzer, Theorem 8). -/
def fStep (P1 : RProg 2 g1) (P2 : RProg 2 g2) (d N : ℕ) :
    HeadProg ((5 + P1.m + P2.m + 2) * d + 1) (Fin (N + 1)) :=
  headSeq ((stepCmd P1 P2).compile (fLay P1.m P2.m d))
    (headSeq (uniformSeek (fSeek P1.m P2.m d))
      (rDispatch (fLay P1.m P2.m d) (sInfo P1.m P2.m) (N + 1) id))

theorem fStep_det (P1 : RProg 2 g1) (P2 : RProg 2 g2) (d N : ℕ) :
    HeadDet (fStep P1 P2 d N) :=
  headSeq_det (RCmd.compile_det _ _)
    (headSeq_det (uniformSeek_det _) (rDispatch_det _ _ _ _))

theorem fStep_exists (P1 : RProg 2 g1) (P2 : RProg 2 g2) (d N : ℕ) (w : List Bool)
    (p : HeadPos ((5 + P1.m + P2.m + 2) * d + 1) w.length) (t : ℕ)
    (hp : FInv P1.m P2.m d w p t)
    (hC1 : rCap ![w.length, t] P1.d ≤ headCap w.length d)
    (hC2 : rCap ![w.length, t] P2.d ≤ headCap w.length d)
    (hI : g2 ![w.length, t] < N + 1) :
    ∃ q, HeadExec w (fStep P1 P2 d N) p ⟨g2 ![w.length, t], hI⟩ q ∧
      FInv P1.m P2.m d w q (t + 1) ∧
      (q (fSeek P1.m P2.m d).readHead).val = min (g1 ![w.length, t]) (w.length + 1) := by
  let L := fLay P1.m P2.m d
  let s : Fin (5 + P1.m + P2.m) → ℕ := fun j => V (L.reg (rI j)) p
  have hinv : RInv L p s := ⟨fun _ => rfl, hp.2.2⟩
  have hlt : ∀ j, s j < headCap w.length d := fun j => headRegValue_bound _ p
  obtain ⟨bb, hrun, hbN, hbC, hbA, hbI⟩ := stepCmd_run P1 P2 (headCap w.length d)
    w.length t hC1 hC2 s hlt hp.1 hp.2.1
  obtain ⟨q1, hex1, -, hinv1⟩ := RRun.sound L w hrun p hinv
  obtain ⟨q2, hex2, hfr2, hx2, hy2, hz2, hpos2⟩ :=
    uniformSeek_exists (fSeek P1.m P2.m d) w q1
  have seekv : ∀ g : Fin (5 + P1.m + P2.m + 2), g.val ≠ 2 → g.val ≠ 4 →
      g.val ≠ 5 + P1.m + P2.m → V (L.reg g) q2 = V (L.reg g) q1 :=
    fun g h2 h4 h5 => seek_frame_value (fSeekSigma P1.m P2.m)
      (fSeekSigma_inj P1.m P2.m) g (fSeek_ne P1.m P2.m g h2 h4 h5) hfr2
  have hN2 : V (L.reg (rI (sN P1.m P2.m))) q2 = w.length :=
    (seekv _ (by simp [rI, sN]) (by simp [rI, sN]) (by simp [rI, sN]; omega)).trans
      ((hinv1.1 _).trans hbN)
  have hC2' : V (L.reg (rI (sCnt P1.m P2.m))) q2 = t + 1 :=
    (seekv _ (by simp [rI, sCnt]) (by simp [rI, sCnt]) (by simp [rI, sCnt]; omega)).trans
      ((hinv1.1 _).trans hbC)
  have hinfo2 : V (L.reg (rI (sInfo P1.m P2.m))) q2 = g2 ![w.length, t] :=
    (seekv _ (by simp [rI, sInfo]) (by simp [rI, sInfo]) (by simp [rI, sInfo]; omega)).trans
      ((hinv1.1 _).trans hbI)
  have hz2' : V (L.reg (rZ (5 + P1.m + P2.m))) q2 = 0 := hz2
  have hxq1 : V (uniformReadTriple (fSeek P1.m P2.m d)).x q1 = g1 ![w.length, t] :=
    (hinv1.1 (sAddr P1.m P2.m)).trans hbA
  obtain ⟨q3, hex3, hfr3, hz3, hU3⟩ := rDispatch_exists L w (sInfo P1.m P2.m) (N + 1) id
    (g2 ![w.length, t]) hI q2 hz2' hinfo2
  have hrh : q3 (fSeek P1.m P2.m d).readHead = q2 (fSeek P1.m P2.m d).readHead :=
    hfr3 _ (readHead_not_mem (5 + P1.m + P2.m + 2) d)
  refine ⟨q3, ?_, ⟨(hU3 _).trans hN2, (hU3 _).trans hC2', hz3⟩, ?_⟩
  · unfold fStep
    exact (headExec_seq_iff w _ _ p q3 _).mpr ⟨q1, hex1,
      (headExec_seq_iff w _ _ q1 q3 _).mpr ⟨q2, hex2, hex3⟩⟩
  · rw [hrh, hpos2, hxq1]

end Programs

end Agafonov.Holzer
