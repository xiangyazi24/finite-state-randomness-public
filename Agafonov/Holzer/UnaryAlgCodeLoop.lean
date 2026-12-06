module
public import Agafonov.Holzer.UnaryAlgTotalCode
public import Agafonov.Holzer.UnaryAlgPaddedGate
public import Agafonov.Holzer.UnaryAlgLoopEntry
public import Agafonov.Holzer.UnaryAlgFinAudit
public import Agafonov.Holzer.UnaryAlgLoopRun
@[expose] public section

/-!
# The outer simulation on a padded source code

The source code identifies the input of the diagonal language. For a nonempty
state set the register encoder substitutes the total search code, and the
inner simulation returns its terminal bit. This gives the outer command of
Holzer's Theorem 17 from the encoder and a command for one round.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

/-- At a padded positive-state entry the encoder replaces the source by its
particular arithmetically numbered search code. -/
def EncodeSpec (n B : ℕ) : Prop :=
  RT (α := ℕ) B (fun W M e s => MainLoopEntry n B W M e s ∧
      paddedCutoff n B e ≤ W ∧ 0 < codeQ e)
    (fun W _ e s => s = startRM n W (transformCode (n + 1) e))

theorem mainLoop_of_encoder_round {n B : ℕ} (hB : 2 ≤ B)
    (hgen : EncodeSpec n B) (hround : RoundBlockSpec n B) : MainLoopSpec n B := by
  obtain ⟨gen, hgen⟩ := hgen
  obtain ⟨loop, hloop⟩ := run_total_loop_of_round hround
  obtain ⟨zero, hzero⟩ := mainLoop_zero_count n B
  let c : RMCmd (Rn n) n := .ifZ (rQ n) zero (.seq gen loop)
  refine ⟨paddedGate n B c, ?_⟩
  rintro W M e s hs he
  obtain ⟨ho, hj, hcut, hM, rfl⟩ := he
  have hentry : MainLoopEntry n B W M e (startRM n W e) := ⟨ho, hj, hcut, hM, rfl⟩
  have hW := (initCutoff_ge ho).trans hcut
  have hqreg := startRM_count n W e
  obtain ⟨t, ht, hex⟩ := paddedGate_run (B := B) (M := M) c e hW ho.pos hcut (MainLoopExit n B M e)
    (fun hpad => by
      by_cases hz : codeQ e = 0
      · obtain ⟨t, ht, hr⟩ := hzero W M e _ hs ⟨hentry, hz⟩
        exact ⟨t, ht, RMExec.ifZ_z (hqreg.trans hz) hr⟩
      · have hq := Nat.pos_of_ne_zero hz
        let E := transformCode (n + 1) e
        have H := transformCode_spec (n := n) (B := B) (e := e) hq
        change Odd E ∧ codeQ E = _ ∧ initCutoff n B E ≤ _ ∧ _ at H
        obtain ⟨hE, hcnt, hEcut, hspec⟩ := H
        have hpos : 0 < codeQ E := by rw [hcnt]; unfold totalStateCount; omega
        have htotal := hspec (B * M) (by rw [hM]; exact Nat.mul_pos (by omega) (pow_pos (by omega) _))
        obtain ⟨_, rfl, hr⟩ := hgen W M e _ hs ⟨hentry, hpad, hq⟩
        have hrep := startRM_rep hB hE hpos (hEcut.trans hpad) hM
        obtain ⟨t, hout, hx⟩ := hloop W M (E, (initScale n B * E) ^ 2) _
          (rm_exec_inv hr hs) ⟨⟨hM, hE, hEcut.trans hpad, rfl⟩, hrep, htotal.1⟩
        exact ⟨t, ⟨hout.1, hout.2.trans htotal.2⟩, RMExec.ifZ_nz (hqreg ▸ hq) (RMExec.seq hr hx)⟩)
  refine ⟨t, ?_, hex⟩
  by_cases hpad : paddedCutoff n B e ≤ W
  · rw [ite_eq_left hpad] at ht
    exact ⟨ht.1, ht.2.trans (and_iff_right hpad).symm⟩
  · rw [ite_eq_right hpad] at ht
    subst t
    have hbit : (startRM n W e).reg (rAccept n) = 0 :=
      startScalar_zero W e 31 (by omega) (by omega) (by omega) (by omega) (by omega)
    simp [SourceLoopExit, hpad, hbit]


end Agafonov.Holzer.Alg
