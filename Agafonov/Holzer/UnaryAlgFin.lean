import Agafonov.Holzer.UnaryAlgFinSpec
import Agafonov.Holzer.UnaryAlgFinWidth
import Agafonov.Holzer.UnaryAlgInitGate
import Agafonov.Holzer.UnaryAlgInitPower
import Agafonov.Holzer.UnaryDiagLower
import Agafonov.Holzer.UnaryOneHead

/-!
# Assembly of the unary head hierarchy

The initialization and loop share the same slots, packing head and scratch
head. Compiling the loop for `n + 1` simulated heads therefore gives exactly
`n + 2` physical heads. Combining it with the diagonal lower bound proves the
supplier for Holzer's Theorem 17 from the register-loop contract.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag

variable {n : ℕ}

private theorem diag_mem {B d e j : ℕ} (hB : 2 ≤ B) (u : List (Fin 1))
    (hN : u.length + 1 = B ^ d) (he : Odd e) (hd : d = e * 2 ^ j) :
    u ∈ Dk (n + 1) B (paddedCutoff n B) ↔
      paddedCutoff n B e ≤ d ∧ BlocksNon (u.length + 1) (codeTab (n + 1) e) := by
  constructor
  · rintro ⟨a, i, ha, hn, hw, hb⟩
    have hpow := Nat.pow_right_injective hB (hN.symm.trans hn)
    have hae := odd_mul_pow_inj ha he (hpow.symm.trans hd)
    subst a
    exact ⟨hpow.symm ▸ hw, hb⟩
  · rintro ⟨hc, hb⟩
    exact ⟨e, j, he, hN.trans (congrArg (B ^ ·) hd), by rw [← hd]; exact hc, hb⟩

private theorem diag_small {B d : ℕ} (hB : 2 ≤ B) (u : List (Fin 1))
    (hN : u.length + 1 = B ^ d) (hd : d < 2) :
    u ∉ Dk (n + 1) B (paddedCutoff n B) := by
  rintro ⟨e, j, he, hpow, hcut, _⟩
  have h := Nat.pow_right_injective hB (hN.symm.trans hpow)
  have hc := (initCutoff_ge he).trans ((initCutoff_le_paddedCutoff n B e).trans hcut)
  omega

private theorem largeWidth_spec {B : ℕ} (hB : 0 < B) (hBbig : 2 ≤ B)
    (hpack : ∏ i : Fin (Rn n), Nat.nth Nat.Prime i.val ≤ B)
    (c : RMCmd (Rn n) n)
    (hloop : ∀ W M e s, RMInv B W M s → MainLoopEntry n B W M e s →
      ∃ t, SourceLoopExit n B W M e t ∧ RMExec B W M c s t)
    (u : List (Fin 1)) (d : ℕ) (hd : 2 ≤ d) (hlen : u.length + 1 = B ^ d) :
    CTr (unaryToBool u)
      (headSeq (rmCompile B hB (initCmd n B c)) (regDec (primeLayout n (Rn n)) (rAccept n)))
      (rmCnt (widthSeed n d)) (fun b _ => b = true ↔ u ∈ Dk (n + 1) B (paddedCutoff n B)) := by
  let M := B ^ (d - 1)
  have hp : B ^ d = B * M := by
    dsimp [M]
    calc B ^ d = B ^ ((d - 1) + 1) := by congr 1; omega
      _ = B * B ^ (d - 1) := pow_succ' _ _
  have hN : u.length + 1 = B * M := hlen.trans hp
  have hi : RMInv B d M (widthSeed n d) := by
    refine ⟨widthSeed_cap n d, fun _ => ?_⟩
    change 1 ≤ B * M
    exact Nat.succ_le_of_lt (Nat.mul_pos hB (pow_pos hB _))
  have E : RMEnv (Rn n) (unaryToBool u) B d M :=
    ⟨by rw [unaryToBool_length, hN], hp.le, hpack, hB⟩
  obtain ⟨e, j, t, he, hde, hresult, hrun⟩ :=
    initCmd_run (B := B) (M := M) c hd hi (SourceLoopExit n B d M) (fun e j he hde hcut hs =>
      hloop d M e _ hs ⟨he, ⟨j, hde⟩, hcut, rfl, rfl⟩)
  have ht := rm_exec_inv hrun hi
  have hdiag := diag_mem (n := n) hBbig u hlen he hde
  have hr : t.reg (rAccept n) ≤ 1 ∧
      (t.reg (rAccept n) = 1 ↔ u ∈ Dk (n + 1) B (paddedCutoff n B)) := by
    by_cases hg : initCutoff n B e ≤ d
    · rw [if_pos hg] at hresult
      refine ⟨hresult.1, hresult.2.trans ?_⟩
      rw [← hN, hdiag]
    · rw [if_neg hg] at hresult
      simp only [hresult, Nat.zero_le, Nat.zero_ne_one, false_iff, true_and]
      exact fun h => hg ((initCutoff_le_paddedCutoff n B e).trans (hdiag.mp h).1)
  refine ct_seq (rm_sound E hrun hi) ?_
  rintro c' _ rfl
  refine ct_weaken (ct_regDec (primeLayout n (Rn n)) (rAccept n) t.reg _
    (rmCnt_a _) (rmCnt_s _) ((enc_le_pow E.hBp ht.1).trans (E.hpow.trans E.hN.ge))) ?_
  rintro b _ ⟨hb, _, _, _⟩
  exact hb.trans ((show 0 < t.reg (rAccept n) ↔ t.reg (rAccept n) = 1 by omega).trans hr.2)

/-- The diagonal language of a loop satisfying its register contract is accepted
by exactly one more head than the simulated table. -/
theorem diagonal_mem_of_mainLoop (hn : 0 < n) (B : ℕ) (hBbig : 2 ≤ B)
    (hpack : ∏ i : Fin (Rn n), Nat.nth Nat.Prime i.val ≤ B) (h : MainLoopSpec n B) :
    Dk (n + 1) B (paddedCutoff n B) ∈ HolzerUniformClass (Fin 1) (n + 2) true false := by
  obtain ⟨c, hc⟩ := h
  let j : Fin n := ⟨0, hn⟩
  have hB : 0 < B := by omega
  let p := headSeq (rmCompile B hB (initCmd n B c)) (regDec (primeLayout n (Rn n)) (rAccept n))
  let P := headBind (widthProg B hB j) fun b => if b then withWidth p else .ret false
  have hdet : HeadDet P := by
    refine HeadDet.bind (widthProg_det B hB j) (fun b => ?_)
    cases b
    · exact HeadDet.ret _
    · exact withWidth_det (headSeq_det (rmCompile_det B hB _) (regDec_det _ _))
  have hlang := unary_class_of_headProg (by omega : 0 < n + 2) P hdet
  have heq : {u : List (Fin 1) | ∃ v, HeadExec (unaryToBool u) P
        (headOrigin (n + 2) (unaryToBool u).length) true v} =
      Dk (n + 1) B (paddedCutoff n B) := by
    apply Set.ext
    intro u
    have hret : TransferReturns (unaryToBool u) P (headOrigin (n + 2) (unaryToBool u).length)
        (fun b _ => b = true ↔ u ∈ Dk (n + 1) B (paddedCutoff n B)) := by
      refine transfer_returns_bind (widthProg_spec B hB hBbig j hpack (unaryToBool u)) ?_
      intro b v hb
      cases b
      · change ¬ ∃ d, (unaryToBool u).length + 1 = B ^ d at hb
        exact transfer_returns_ret (by
          simp only [Bool.false_eq_true, false_iff]
          rintro ⟨e, z, _, hpow, _, _⟩
          exact hb ⟨e * 2 ^ z, (congrArg (· + 1) (unaryToBool_length u)).trans hpow⟩)
      · change ∃ d, (unaryToBool u).length + 1 = B ^ d ∧ cvOf v = rmCnt (widthSeed n d) at hb
        obtain ⟨d, hlen, hv⟩ := hb
        have hlen' : u.length + 1 = B ^ d := by rwa [unaryToBool_length] at hlen
        exact withWidth_spec hB hpack hlen
          (fun hd => by simp only [Bool.false_eq_true, false_iff]; exact diag_small hBbig u hlen' hd)
          (fun hd => largeWidth_spec hB hBbig hpack c hc u d hd hlen') v hv
    constructor
    · rintro ⟨v, hv⟩
      exact (hret.2 _ _ hv).mp rfl
    · intro hu
      obtain ⟨b, v, hv⟩ := hret.1
      have hb := (hret.2 b v hv).mpr hu
      exact ⟨v, hb ▸ hv⟩
  exact heq ▸ hlang

/-- The unary hierarchy supplier conditional on the register-loop implementation. -/
theorem unaryHierarchySupplier_of_mainLoop
    (h : ∀ n, 0 < n → MainLoopSpec n (diagRadix n)) : HolzerUnaryHierarchySupplier := by
  intro k hk
  cases k with
  | zero => omega
  | succ n =>
    by_cases hn : 0 < n
    · exact ⟨Dk (n + 1) (diagRadix n) (paddedCutoff n (diagRadix n)),
        diagonal_mem_of_mainLoop hn _ (diagRadix_prime n).two_le (diagRadix_pack n) (h n hn),
        dk_not_in_class _ _ _ (diagRadix_prime n).two_le⟩
    · have he : n = 0 := by omega
      subst n
      exact holzerUnaryHierarchy_one

#check @unaryHierarchySupplier_of_mainLoop
#print axioms diagonal_mem_of_mainLoop
#print axioms unaryHierarchySupplier_of_mainLoop

end Agafonov.Holzer.Alg
