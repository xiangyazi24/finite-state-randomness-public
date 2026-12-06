module
public import Agafonov.Closing.Holzer2.UnaryNfaRegisterFile
public import Agafonov.Closing.Holzer2.UnaryNfaCapacity
public import Agafonov.Closing.Holzer2.UnaryNfaClassifierArithmetic
public import Agafonov.Closing.Holzer2.UnaryNfaAcceptArithmetic
public import Agafonov.Closing.Holzer2.UnarySimulation
@[expose] public section

/-!
# Finite-head recognition of the unary nonacceptance diagonal

Monien, *Two-way multihead automata over a one-letter alphabet*,
Lemma 1, and Immerman, *Nondeterministic Space Is Closed Under
Complementation*, Theorem 1. A dyadic length identifies the decoded
machine, and inductive counting recognizes its nonacceptance.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

private theorem unaryNfaDiagCount_iff {k n code : ℕ} (w : List (Fin 1))
    (hn : w.length = n) (hpow : n = 2 ^ code) :
    w ∈ unaryNfaDiagonal k ↔
      ¬ ∃ v t, CountReach (unaryNfaEdge (unaryNfaDecode k code).2 n)
        (unaryNfaStart (unaryNfaDecode k code).2 n) t v ∧
        unaryNfaAcceptQuery (unaryNfaDecode k code).2 n v = true := by
  subst n
  rw [unaryNfaDiagonal_counting_iff]
  constructor
  · rintro ⟨e, he, hc⟩
    have hcode : e = code := by
      have h₁ := unaryNfaExponent_pow e
      have h₂ := unaryNfaExponent_pow code
      rw [← he, hpow] at h₁
      exact h₁.symm.trans h₂
    subst e
    exact (reachCountReject_iff _ _ _).mp hc
  · intro h
    exact ⟨code, hpow, (reachCountReject_iff _ _ _).mpr h⟩

/-- A fixed number of heads recognizes the unary diagonal at each
fixed source head count (Monien, Lemma 1). -/
theorem unaryNfaDiagonal_mem_some (k : ℕ) :
    ∃ j, unaryNfaDiagonal k ∈ HolzerUniformClass (Fin 1) j false false := by
  obtain ⟨G⟩ := regComp_unaryNfaDyadic (RegComp.coord 1 0)
  obtain ⟨E⟩ := regComp_unaryNfaExponent (RegComp.coord 1 0)
  obtain ⟨V⟩ := regComp_unaryNfaVertexCount k
  obtain ⟨S⟩ := regComp_unaryNfaStartNumber k
  obtain ⟨C⟩ := regComp_unaryNfaClassifierIndicator k
  obtain ⟨A⟩ := regComp_unaryNfaAcceptIndicator k
  let W := G.m + E.m + V.m + S.m + C.m + A.m
  let d := (k + 2 + 7) * (G.d + E.d + V.d + S.d + C.d + A.d + 1)
  have hWg : G.m ≤ W := by dsimp [W]; omega
  have hWe : E.m ≤ W := by dsimp [W]; omega
  have hWv : V.m ≤ W := by dsimp [W]; omega
  have hWs : S.m ≤ W := by dsimp [W]; omega
  have hWc : C.m ≤ W := by dsimp [W]; omega
  have hWa : A.m ≤ W := by dsimp [W]; omega
  let K := unaryCountHeads W d
  let L := unaryCountLayout W d
  let single : Fin 1 → Fin 13 := fun _ => 8
  let double : Fin 2 → Fin 13 := ![8, 9]
  let check := unaryCountPredicate (d := d) G hWg single
  let exponent := unaryCountValue (d := d) E hWe single 9
  let order := unaryCountValue (d := d) V hWv double 3
  let source := unaryCountValue (d := d) S hWs double 0
  let edge := unaryCountPredicate (d := d) C hWc ![8, 9, 5, 6]
  let query := unaryCountPredicate (d := d) C hWc ![8, 9, 1, 11]
  let accept := unaryCountPredicate (d := d) A hWa ![8, 9, 1]
  let count := unaryNfaCountProgram L edge query accept
  let main : HeadProg K Bool :=
    headSeq exponent (headSeq order (headSeq source (headSeq ((RCmd.inc 10).compile L)
      (headBind count fun hit => .ret (!hit)))))
  let prog : HeadProg K Bool :=
    headSeq (unaryCountLength W d) (headBind check fun ok => if ok then main else .ret false)
  have hdegree (r s : ℕ) (hr : r ≤ 4)
      (hs : s ≤ G.d + E.d + V.d + S.d + C.d + A.d) :
      (k + 2 + r + 3) * (s + 1) ≤ d :=
    Nat.mul_le_mul (by omega) (by omega)
  have hcapLow (n : ℕ) : n + 2 ≤ (n + 2) ^ (k + 2) := by
    calc
      n + 2 = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hd : 1 ≤ d := by
    have hh := hdegree 1 G.d (by decide) (by omega)
    exact (Nat.mul_pos (by omega) (by omega : 0 < G.d + 1)).trans_le hh
  have hcapPos (n : ℕ) : n + 2 ≤ headCap n d := by
    unfold headCap
    calc
      n + 2 = (n + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hd
  have hP (w : List (Fin 1)) :
      TransferReturns (unaryToBool w) prog (headOrigin K (unaryToBool w).length)
        (fun bit _ => bit = true ↔ w ∈ unaryNfaDiagonal k) := by
    let b := unaryToBool w
    let n := w.length
    have hn : b.length = n := unaryToBool_length w
    let a₀ : Fin 13 → ℕ := uniformRegWrite (fun _ => 0) 8 n
    have ha₀ : a₀ 8 = n := uniformRegWrite_self _ _ _
    have ha₀cap (i : Fin 1) : a₀ (single i) < (b.length + 2) ^ (k + 2) := by
      rw [show a₀ (single i) = n from ha₀, hn]
      exact (by omega : n < n + 2).trans_le (hcapLow n)
    unfold prog headSeq
    have hl := unaryCountLength_returns W d b (by have := hcapPos b.length; omega)
    have hstate : uniformRegWrite (fun _ : Fin 13 => 0) 8 b.length = a₀ :=
      congrArg (uniformRegWrite (fun _ : Fin 13 => 0) 8) hn
    rw [hstate] at hl
    refine transfer_returns_bind hl ?_
    intro _ p hp
    refine transfer_returns_bind (unaryCountPredicate_returns G hWg single hp
      (registerCall_capacity G _ ha₀cap (hdegree 1 G.d (by decide) (by omega)))) ?_
    rintro ok q ⟨hq, hok⟩
    change (ok = true ↔ (if 2 ^ Nat.log 2 n = n then 1 else 0) ≠ 0) at hok
    have hguard : ok = true ↔ ∃ code, n = 2 ^ code := by
      rw [hok, ← unaryNfaDyadic_iff]
      split <;> simp_all
    cases ok with
    | false =>
        apply transfer_returns_ret
        constructor
        · intro h
          cases h
        · rintro ⟨code, hcode, _⟩
          exact hguard.mpr ⟨code, hcode⟩
    | true =>
        obtain ⟨code, hpow⟩ := hguard.mp rfl
        have hlog : Nat.log 2 n = code := by rw [hpow, unaryNfaExponent_pow]
        let machine := unaryNfaDecode k code
        let N := layerGapConfigCount k machine.1 n
        let start := unaryNfaStart machine.2 n
        let rel := unaryNfaEdge machine.2 n
        let target := unaryNfaAcceptQuery machine.2 n
        have hcode : code < (n + 2) ^ (k + 2) := (unaryNfaInitialization_capacity k hpow).2.2.2.2
        have hN : N < (n + 2) ^ (k + 2) := by
          change layerGapConfigCount k (unaryNfaDecode k code).1 n < _
          rw [← unaryNfaVertexCount_eq]
          exact (unaryNfaInitialization_capacity k hpow).2.1
        have hlength : n < (n + 2) ^ (k + 2) := (by omega : n < n + 2).trans_le (hcapLow n)
        have hvalue (a : Fin 13 → ℕ) (ha : UnaryNfaCountInput n code a) :
            (fun i => a (double i)) = ![n, code] := by
          funext i
          fin_cases i
          · exact ha.1
          · exact ha.2
        have hdouble (a : Fin 13 → ℕ) (ha : UnaryNfaCountInput n code a) (i : Fin 2) :
            a (double i) < (b.length + 2) ^ (k + 2) := by
          change (fun i => a (double i)) i < _
          rw [hvalue a ha, hn]
          fin_cases i
          · exact hlength
          · exact hcode
        have htriple (a : Fin 13 → ℕ) (ha : UnaryNfaCountInput n code a)
            (i : Fin 13) (x : Fin N) (hx : a i = x.val) :
            (fun j : Fin 3 => a (![8, 9, i] j)) = ![n, code, x.val] := by
          funext j
          fin_cases j
          · exact ha.1
          · exact ha.2
          · exact hx
        have hquad (a : Fin 13 → ℕ) (ha : UnaryNfaCountInput n code a)
            (i j : Fin 13) (x y : Fin N) (hx : a i = x.val) (hy : a j = y.val) :
            (fun z : Fin 4 => a (![8, 9, i, j] z)) = ![n, code, x.val, y.val] := by
          funext z
          fin_cases z
          · exact ha.1
          · exact ha.2
          · exact hx
          · exact hy
        have htriCap (x : Fin N) (i : Fin 3) :
            ![n, code, x.val] i < (b.length + 2) ^ (k + 2) := by
          rw [hn]
          fin_cases i
          · exact hlength
          · exact hcode
          · exact x.isLt.trans hN
        have hquadCap (x y : Fin N) (i : Fin 4) :
            ![n, code, x.val, y.val] i < (b.length + 2) ^ (k + 2) := by
          rw [hn]
          fin_cases i
          · exact hlength
          · exact hcode
          · exact x.isLt.trans hN
          · exact y.isLt.trans hN
        have heSpec : UnaryNfaPathEdgeSpecAt L unaryNfaCountRegisters.path b rel edge
            (UnaryNfaCountInput n code) := by
          intro a p x y hp ha _ hx hy
          have he := hquad a ha 5 6 x y hx hy
          refine transfer_returns_weaken (unaryCountPredicate_returns C hWc ![8, 9, 5, 6]
            hp (registerCall_capacity C _ (by intro i; rw [congrFun he i]; exact hquadCap x y i)
              (hdegree 4 C.d (by decide) (by omega)))) ?_
          intro bit _ ⟨hr, hbit⟩
          rw [he, unaryNfaClassifierIndicator_nonzero_iff, Bool.or_eq_true_iff,
            decide_eq_true_iff] at hbit
          exact ⟨hr, hbit⟩
        have hqSpec (y : Fin N) : UnaryNfaScanQuerySpecAt L unaryNfaCountRegisters b
            (reachQuery rel y) query (fun a => UnaryNfaCountInput n code a ∧ a 11 = y.val) := by
          intro a p x hp ha _ hx
          have he := hquad a ha.1 1 11 x y hx ha.2
          refine transfer_returns_weaken (unaryCountPredicate_returns C hWc ![8, 9, 1, 11]
            hp (registerCall_capacity C _ (by intro i; rw [congrFun he i]; exact hquadCap x y i)
              (hdegree 4 C.d (by decide) (by omega)))) ?_
          intro bit _ ⟨hr, hbit⟩
          refine ⟨hr, Bool.eq_iff_iff.mpr ?_⟩
          rw [he, unaryNfaClassifierIndicator_nonzero_iff] at hbit
          exact hbit
        have haSpec : UnaryNfaScanQuerySpecAt L unaryNfaCountRegisters b target accept
            (UnaryNfaCountInput n code) := by
          intro a p x hp ha _ hx
          have he := htriple a ha 1 x hx
          refine transfer_returns_weaken (unaryCountPredicate_returns A hWa ![8, 9, 1]
            hp (registerCall_capacity A _ (by intro i; rw [congrFun he i]; exact htriCap x i)
              (hdegree 3 A.d (by decide) (by omega)))) ?_
          intro bit _ ⟨hr, hbit⟩
          refine ⟨hr, Bool.eq_iff_iff.mpr ?_⟩
          rw [he, unaryNfaAcceptIndicator_nonzero_iff] at hbit
          exact hbit
        change TransferReturns b main q _
        unfold main headSeq
        refine transfer_returns_bind (unaryCountValue_returns E hWe single 9 hq
          (registerCall_capacity E _ ha₀cap (hdegree 1 E.d (by decide) (by omega)))) ?_
        intro _ u hu
        let a₁ := uniformRegWrite a₀ 9 code
        change RInv L u (uniformRegWrite a₀ 9 (Nat.log 2 n)) at hu
        rw [hlog] at hu
        have hin₁ : UnaryNfaCountInput n code a₁ :=
          ⟨(uniformRegWrite_ne _ _ (by decide : (8 : Fin 13) ≠ 9)).trans ha₀,
            uniformRegWrite_self _ _ _⟩
        refine transfer_returns_bind (unaryCountValue_returns V hWv double 3 hu
          (registerCall_capacity V _ (hdouble a₁ hin₁) (hdegree 2 V.d (by decide) (by omega)))) ?_
        intro _ x hx
        rw [hvalue a₁ hin₁, unaryNfaVertexCount_eq] at hx
        let a₂ := uniformRegWrite a₁ 3 N
        have ha₂ (i : Fin 13) (hi : i ≠ 3) : a₂ i = a₁ i := uniformRegWrite_ne _ _ hi
        have hin₂ : UnaryNfaCountInput n code a₂ :=
          ⟨(ha₂ 8 (by decide)).trans hin₁.1, (ha₂ 9 (by decide)).trans hin₁.2⟩
        refine transfer_returns_bind (unaryCountValue_returns S hWs double 0 hx
          (registerCall_capacity S _ (hdouble a₂ hin₂) (hdegree 2 S.d (by decide) (by omega)))) ?_
        intro _ y hy
        rw [hvalue a₂ hin₂, unaryNfaStartNumber_eq] at hy
        let a₃ := uniformRegWrite a₂ 0 start.val
        have ha₃ (i : Fin 13) (hi : i ≠ 0) : a₃ i = a₂ i := uniformRegWrite_ne _ _ hi
        have hz (i : Fin 13) (h₀ : i ≠ 0) (h₃ : i ≠ 3) (h₉ : i ≠ 9) (h₈ : i ≠ 8) :
            a₃ i = 0 := by
          rw [ha₃ i h₀, ha₂ i h₃]
          dsimp only [a₁, a₀]
          rw [uniformRegWrite_ne _ _ h₉, uniformRegWrite_ne _ _ h₈]
        have hc : a₃ 10 + 1 < headCap b.length d := by
          rw [hz 10 (by decide) (by decide) (by decide) (by decide)]
          have := hcapPos b.length
          omega
        refine transfer_returns_bind (transfer_of_sound L b (.inc 10) y hy
          (RRun.sound L b (.inc 10 a₃ hc))) ?_
        intro _ z hz'
        let a := uniformRegWrite a₃ 10 (a₃ 10 + 1)
        have ha (i : Fin 13) (hi : i ≠ 10) : a i = a₃ i := uniformRegWrite_ne _ _ hi
        have hin : UnaryNfaCountInput n code a := by
          constructor
          · rw [ha 8 (by decide), ha₃ 8 (by decide), hin₂.1]
          · rw [ha 9 (by decide), ha₃ 9 (by decide), hin₂.2]
        have hs : a 0 = start.val := by
          rw [ha 0 (by decide)]
          dsimp only [a₃]
          rw [uniformRegWrite_self]
        have hlim : a 3 = N := by
          rw [ha 3 (by decide), ha₃ 3 (by decide)]
          dsimp only [a₂]
          rw [uniformRegWrite_self]
        have ht : a 2 = 0 := (ha 2 (by decide)).trans (hz 2 (by decide) (by decide) (by decide) (by decide))
        have ho : a 10 = 1 := by
          dsimp only [a]
          rw [uniformRegWrite_self, hz 10 (by decide) (by decide) (by decide) (by decide)]
        refine transfer_returns_bind (unaryNfaCountProgram_returns L rel start target
          heSpec hqSpec haSpec hz' hin hs hlim ht ho) ?_
        intro hit _ hhit
        apply transfer_returns_ret
        have hdiag := unaryNfaDiagCount_iff (k := k) w rfl hpow
        rw [hdiag, ← hhit]
        cases hit <;> simp
  have hk : 0 < K := by
    change 0 < (unaryCountSize W + 2) * d + 1
    exact Nat.succ_pos _
  have hc := unary_nfa_class_of_headProg hk prog
  refine ⟨K, ?_⟩
  have he : unaryNfaDiagonal k =
      {w : List (Fin 1) | ∃ v, HeadExec (unaryToBool w) prog
        (headOrigin K (unaryToBool w).length) true v} := by
    ext w
    constructor
    · intro hw
      obtain ⟨bit, v, hv⟩ := (hP w).1
      have hbit := ((hP w).2 bit v hv).mpr hw
      exact ⟨v, hbit ▸ hv⟩
    · rintro ⟨v, hv⟩
      exact ((hP w).2 true v hv).mp rfl
  rwa [he]


end Agafonov.Closing.Holzer2
