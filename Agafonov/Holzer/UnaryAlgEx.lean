module
public import Agafonov.Holzer.UnaryAlgTab
@[expose] public section

/-!
# Explicit-state wrappers for existential register programs (Theorem 17, register layer)

The register file is described by an explicit function of the ghost variable; every wrapper
states the register file after the command as an explicit `Function.update` of the one before.
-/


namespace Agafonov.Holzer

variable {R S : ℕ} {α : Type}

local notation "upd" => Function.update

theorem clean_updP {E : Env R} {k : ℕ} {x : Fin R → ℕ} (h : Ex.Clean E k x) {d : Fin R}
    (p : E.Plain d) (v : ℕ) : Ex.Clean E k (upd x d v) :=
  Clean.upd_other h p.1 p.2.1 p.2.2 v

theorem rg_eq_iff {n i j : ℕ} (hi : i < 80 + 8 * (n + 1)) (hj : j < 80 + 8 * (n + 1)) :
    rg n i = rg n j ↔ i = j :=
  ⟨rg_inj hi hj, fun h => by rw [h]⟩

theorem plain_lt {n i : ℕ} (hi : i < 10) : (registerEnv n).Plain (rg n i) :=
  envR_plain (by omega) (Or.inl hi)

theorem plain_ge {n i : ℕ} (hi : i < 80 + 8 * (n + 1)) (h : 24 ≤ i) : (registerEnv n).Plain (rg n i) :=
  envR_plain hi (Or.inr h)

namespace RT

variable {B : ℕ}

/-- Assign an expression, explicit-state form. -/
theorem asgE (E : Env R) (d : Fin R) (e : Ex R) (hr : E.RegsOk e) (hD : Ex.dep e ≤ E.D)
    (hd : E.Plain d) (f : ℕ → α → Fin R → ℕ) (H : ℕ → ℕ → α → (Fin S → ℕ) → Prop)
    (hC : ∀ W M a sl, H W M a sl → Ex.Clean E 0 (f W a))
    (hk : ∀ W M a sl, H W M a sl → Ex.ok W (f W a) e) :
    RT (S := S) B (fun W M a s => s.reg = f W a ∧ H W M a s.slot)
      (fun W M a s => s.reg = upd (f W a) d (Ex.eval (f W a) e) ∧ H W M a s.slot) := by
  refine RT.assign E d e hr hD hd.1 ?_ ?_
  · intro W M a s _ hp
    rw [hp.1]
    exact ⟨hC W M a _ hp.2, hk W M a _ hp.2⟩
  · intro W M a s _ hp
    refine ⟨?_, hp.2⟩
    show upd s.reg d (Ex.eval s.reg e) = _
    rw [hp.1]

/-- `X := E / 2 ^ P`, explicit-state form. -/
theorem shrE (E : Env R) (rE rP rX rC : Fin R)
    (pE : E.Plain rE) (pP : E.Plain rP) (pX : E.Plain rX) (pC : E.Plain rC)
    (hXE : rX ≠ rE) (hXP : rX ≠ rP) (hXC : rX ≠ rC) (hCE : rC ≠ rE) (hCP : rC ≠ rP)
    (hD : 4 ≤ E.D) (f : ℕ → α → Fin R → ℕ) (H : ℕ → ℕ → α → (Fin S → ℕ) → Prop)
    (hC : ∀ W M a sl, H W M a sl → Ex.Clean E 0 (f W a))
    (hE : ∀ W M a sl, H W M a sl → f W a rE ≤ W) (hP : ∀ W M a sl, H W M a sl → f W a rP ≤ W)
    (hW : ∀ W M a sl, H W M a sl → 2 ≤ W) :
    RT (S := S) B (fun W M a s => s.reg = f W a ∧ H W M a s.slot)
      (fun W M a s => s.reg = upd (upd (f W a) rX (f W a rE / 2 ^ f W a rP)) rC 0 ∧ H W M a s.slot) := by
  refine RT.ofRun (shrCmd E rE rP rX rC)
    (fun W M a ρ => upd (upd ρ rX (ρ rE / 2 ^ ρ rP)) rC 0) ?_ ?_
  · intro W M a s _ hp
    have h1 : Ex.Clean E 0 s.reg := by rw [hp.1]; exact hC W M a _ hp.2
    have h2 : s.reg rE ≤ W := by rw [hp.1]; exact hE W M a _ hp.2
    have h3 : s.reg rP ≤ W := by rw [hp.1]; exact hP W M a _ hp.2
    exact shr_run (B := B) (W := W) (M := M) (S := S) E rE rP rX rC pE pP pX pC hXE hXP hXC hCE
      hCP hD s.reg h1 h2 h3 (hW W M a _ hp.2)
  · intro W M a s _ hp
    refine ⟨?_, hp.2⟩
    show upd (upd s.reg rX (s.reg rE / 2 ^ s.reg rP)) rC 0 = _
    rw [hp.1]

/-- `Y := 2 ^ P`, explicit-state form. -/
theorem pow2E (E : Env R) (rP rY rC : Fin R)
    (pP : E.Plain rP) (pY : E.Plain rY) (pC : E.Plain rC)
    (hYP : rY ≠ rP) (hYC : rY ≠ rC) (hCP : rC ≠ rP)
    (hD : 4 ≤ E.D) (f : ℕ → α → Fin R → ℕ) (H : ℕ → ℕ → α → (Fin S → ℕ) → Prop)
    (hC : ∀ W M a sl, H W M a sl → Ex.Clean E 0 (f W a))
    (hW : ∀ W M a sl, H W M a sl → 2 ^ f W a rP ≤ W) :
    RT (S := S) B (fun W M a s => s.reg = f W a ∧ H W M a s.slot)
      (fun W M a s => s.reg = upd (upd (f W a) rY (2 ^ f W a rP)) rC 0 ∧ H W M a s.slot) := by
  refine RT.ofRun (pow2Cmd E rP rY rC)
    (fun W M a ρ => upd (upd ρ rY (2 ^ ρ rP)) rC 0) ?_ ?_
  · intro W M a s _ hp
    have h1 : Ex.Clean E 0 s.reg := by rw [hp.1]; exact hC W M a _ hp.2
    have h2 : 2 ^ s.reg rP ≤ W := by rw [hp.1]; exact hW W M a _ hp.2
    exact pow2_run (B := B) (W := W) (M := M) (S := S) E rP rY rC pP pY pC hYP hYC hCP hD
      s.reg h1 h2
  · intro W M a s _ hp
    refine ⟨?_, hp.2⟩
    show upd (upd s.reg rY (2 ^ s.reg rP)) rC 0 = _
    rw [hp.1]

end RT

end Agafonov.Holzer
