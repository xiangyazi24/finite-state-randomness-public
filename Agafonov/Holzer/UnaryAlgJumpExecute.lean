module
public import Agafonov.Holzer.UnaryAlgJumpCommit
public import Agafonov.Holzer.UnaryAlgJumpInverse
public import Agafonov.Holzer.UnaryAlgJumpMagnitude
public import Agafonov.Holzer.UnaryAlgJumpOffset
public import Agafonov.Holzer.UnaryAlgLoopRun
@[expose] public section

/-!
# Register execution of a selected far jump (Holzer, Theorem 17)

Read the winner's original position before changing any slot. The scalar passes keep
the old head map and positions available to the quotient updates.
-/

namespace Agafonov.Holzer.Alg

open Agafonov.Holzer Agafonov.Holzer.Diag Agafonov.Holzer.Sim

variable {n : ℕ}

/-- Entry file, represented state, and winning head after a far checkpoint's selection. -/
structure FarJumpInput (n : ℕ) where
  entry : RMState (Rn n) n
  gh : Gh n
  winner : Fin (n + 1)

/-- The table decoded from the simulated code. -/
abbrev FarJumpInput.tab (a : FarJumpInput n) : Tab (n + 1) := codeTab (n + 1) a.gh.e

/-- The mathematical geometry of the selected winner. -/
noncomputable def FarJumpInput.geometry (a : FarJumpInput n) : JumpGeometry n :=
  ⟨a.tab, a.gh.st, a.winner, a.gh.Z⟩

/-- Inputs to the exact jump after winner selection. -/
structure FarJumpPre (B W M : ℕ) (a : FarJumpInput n) : Prop where
  rep : Rep n W a.gh.Z a.gh.e (B * M) a.gh.st a.entry
  modulus : M = B ^ (W - 1)
  base_bound : B ≤ a.gh.Z
  scale_bound : 5 * (a.tab.q + 1) ^ 2 ≤ a.gh.Z
  phase : a.gh.st.m = a.tab.q + 1
  anchor_far : 2 * a.tab.q + 2 < a.gh.st.e
  slots_far : ∀ j, ¬ near (B * M) a.tab.q (a.gh.st.xs j)
  winner : IsWin (B * M) a.tab a.gh.st a.winner
  head : a.entry.reg (rWinHead n) = a.winner.val
  location : a.entry.reg (rWinLoc n) = (a.gh.st.f a.winner).val
  drift : ∀ h, (a.entry.reg (rDp n h.val) : ℤ) - a.entry.reg (rDn n h.val) = a.geometry.drift h

private theorem FarJumpPre.tape {B W M : ℕ} {a : FarJumpInput n} (h : FarJumpPre B W M a) :
    B * M = B ^ W := by
  have hW : 0 < W := by have := h.rep.good.hZ; have := h.rep.zW; omega
  rw [h.modulus, ← pow_succ', show W - 1 + 1 = W by omega]

private theorem FarJumpPre.far {B W M : ℕ} {a : FarJumpInput n} (h : FarJumpPre B W M a) :
    ∀ j, 2 * a.tab.q + 2 < a.gh.st.lp (B * M) j ∧ 2 * a.tab.q + 2 < B * M - a.gh.st.lp (B * M) j :=
  far_of_not_near h.rep.hI h.rep.hN h.anchor_far h.slots_far

private theorem FarJumpPre.driftCap {B W M : ℕ} {a : FarJumpInput n} (h : FarJumpPre B W M a) :
    ∀ i, |a.geometry.drift i| ≤ a.tab.q := by
  have hv : a.tab.Valid := codeTab_valid _ _ h.rep.hq0
  have hl := lookback_of_inv hv h.rep.hI h.phase h.far
  obtain ⟨_, hp, hd, _⟩ := jump_safe hv hl (a.gh.st.hp (B * M)) (fun i => h.far (a.gh.st.f i))
  exact fun i => (hd i).trans (by exact_mod_cast hp)

private theorem FarJumpPre.magCap {B W M : ℕ} {a : FarJumpInput n} (h : FarJumpPre B W M a) :
    a.geometry.magnitude ≤ a.tab.q := by
  have hd := h.driftCap a.winner
  rw [Int.abs_eq_natAbs] at hd
  exact_mod_cast hd

private theorem FarJumpPre.offsetCap {B W M : ℕ} {a : FarJumpInput n} (h : FarJumpPre B W M a) :
    a.gh.st.e ≤ 3 * (a.tab.q + 1) := by
  have he := h.rep.hI.he
  change a.gh.st.e ≤ 2 * a.tab.q + 2 + a.gh.st.m at he
  rw [h.phase] at he
  omega

/-- Interpret the selected physical slot, or the last location for a virtual winner. -/
def farJumpSite (n : ℕ) (site : Option (Fin n)) : Fin (n + 1) :=
  site.elim (Fin.last n) Fin.castSucc

private def jumpActual (n : ℕ) (site : Option (Fin n)) (hn : 0 < n) : Fin n :=
  site.getD ⟨0, hn⟩

private def jumpReverse (virtual right side : Bool) : Bool :=
  if virtual then decide (right ≠ side) else right

private theorem jump_approach_position {N e : ℕ} (he : e ≤ N) (r s : Bool) :
    (if jumpReverse true r s then N - e else e) =
      (if r then N - apos N s e else apos N s e) := by
  have he' : N - (N - e) = e := by omega
  cases r <;> cases s <;> simp [jumpReverse, apos, he']

private def FarJumpScratch (i : ℕ) : Prop :=
  (24 ≤ i ∧ i < 65) ∨ (68 ≤ i ∧ i < 80)

private theorem keepFar {W Z : ℕ} {s₀ s : RMState (Rn n) n} {J : Fin n → Prop}
    (h : FrameT n W Z FarJumpScratch J s₀ s) {i : ℕ} (hi : i < Rn n)
    (hbound : i < 24 ∨ (65 ≤ i ∧ i < 68) ∨ 80 ≤ i) : s.reg (rg n i) = s₀.reg (rg n i) :=
  h.reg i hi (by unfold FarJumpScratch; omega)

private theorem joinFar {W Z : ℕ} {s₀ s s' : RMState (Rn n) n} {T : ℕ → Prop} {J : Fin n → Prop}
    (h : FrameT n W Z FarJumpScratch (fun _ => False) s₀ s) (hf : FrameT n W Z T J s s')
    (ht : ∀ i, T i → FarJumpScratch i) : FrameT n W Z FarJumpScratch J s₀ s' :=
  (h.trans hf).mono (fun i hw => hw.elim id (ht i)) (fun _ hj => hj.elim False.elim id)

/-- Assemble the selected jump after its site and orientation have been identified. -/
theorem farJumpAt (B : ℕ) (hB : B.Prime) (hn : 0 < n) (head : Fin (n + 1))
    (site : Option (Fin n)) (right side : Bool) :
    RT (S := n) B
      (fun W M (a : FarJumpInput n) s => s = a.entry ∧ FarJumpPre B W M a ∧
        a.winner = head ∧ a.gh.st.f a.winner = farJumpSite n site ∧
        a.geometry.side = right ∧ a.gh.st.α = side)
      (fun W M a s => Rep n W a.gh.Z a.gh.e (B * M) (a.gh.st.jump (B * M) a.tab a.winner) s) := by
  have hRn : Rn n = 80 + 8 * (n + 1) := rfl
  let j := jumpActual n site hn
  let vr := site.isNone
  let rev := jumpReverse vr right side
  obtain ⟨ca, ha⟩ := jumpWinnerMagnitude (n := n) B head
  obtain ⟨cr, hr⟩ := jumpSlotResidues B j
  obtain ⟨co, ho⟩ := jumpOffset (n := n) B vr rev
  obtain ⟨cd, hd⟩ := jumpPrepareDivisor (n := n) B hB
  have hsched : RT (S := n) B
      (fun W M (a : JumpScheduleInput n) s => s = a.entry ∧ Good n W a.geometry.Z s.reg ∧
        JumpSchedulePre B W M a ∧ a.geometry.old.f a.geometry.head = farJumpSite n site ∧
        a.geometry.side = right ∧ a.geometry.old.α = side)
      (fun W _ a s => FrameT n W a.geometry.Z JumpSlotWrites (fun _ => True) a.entry s ∧
        ∀ i : Fin n, s.slot i = a.target B W (site.elim i.castSucc
          (fun w => if i = w then Fin.last n else i.castSucc))) := by
    cases site with
    | none => exact jumpScheduleVirtual B hB.two_le right side
    | some w => exact jumpSchedulePhysical B hB.two_le right side w
  obtain ⟨cs, hs⟩ := hsched
  obtain ⟨cc, hc⟩ := jumpCommit (n := n) B right site
  refine ⟨.seq ca (.seq cr (.seq co (.seq cd (.seq cs cc)))), ?_⟩
  rintro W M a s hinv ⟨rfl, h, hhead, hsite, hright, hside⟩
  let Z := a.gh.Z
  let g := a.geometry
  let N := B * M
  let D := g.magnitude
  have hW : 0 < W := by have := h.rep.good.hZ; have := h.rep.zW; omega
  have hpow := h.tape
  have hD : 0 < D := Int.natAbs_pos.mpr h.winner.1
  have hDZ : D ≤ Z := by
    have hm : D ≤ codeQ a.gh.e := h.magCap
    have hz := h.rep.hz4
    change D ≤ a.gh.Z
    omega
  have hDhead : (g.drift a.winner).natAbs = D := rfl
  have hdrift : (a.entry.reg (rDp n head.val) : ℤ) - a.entry.reg (rDn n head.val) = g.drift a.winner := by
    rw [← hhead]
    exact h.drift a.winner
  obtain ⟨s₁, ⟨f₁, hM₁, hDv₁⟩, he₁⟩ := ha W M ⟨a.entry, Z, g.drift a.winner⟩ a.entry hinv
    ⟨rfl, h.rep.good, hdrift, by change (g.drift a.winner).natAbs ≤ Z; rw [hDhead]; exact hDZ⟩
  have F₁ := f₁.mono (T' := FarJumpScratch) (fun i hi => by unfold JumpMagnitudeWrites FarJumpScratch at *; omega)
    (fun _ hw => hw)
  have preR : JumpResiduePre B W M j ⟨s₁, Z⟩ := by
    have hj := (h.far j.castSucc).2
    rw [lp_cast, ← h.rep.sl j, ← (f₁.slot j (by simp)), hpow] at hj
    refine ⟨hB.two_le, h.base_bound, hW, (keepFar F₁ (by omega) (Or.inl (by omega))).trans h.rep.rwd,
      h.modulus, by change s₁.slot j < B ^ W; omega, ?_⟩
    change 0 < s₁.reg (rDv n)
    rw [hDv₁, hDhead]
    exact hD
  have inv₁ := rm_exec_inv he₁ hinv
  obtain ⟨s₂, ⟨f₂, hsmod, hemod⟩, he₂⟩ := hr W M ⟨s₁, Z⟩ s₁ inv₁ ⟨rfl, f₁.good, preR⟩
  have F₂ := joinFar F₁ f₂ (fun i hi => by unfold JumpResidueWrites FarJumpScratch at *; omega)
  have hDv₂ := (f₂.reg 39 (by omega) (by unfold JumpResidueWrites; omega)).trans hDv₁
  have hM₂ := (f₂.reg 68 (by omega) (by unfold JumpResidueWrites; omega)).trans hM₁
  let x := site.elim a.gh.st.e a.gh.st.xs
  let ofst : JumpOffsetInput n := ⟨s₂, Z, a.tab.q, x⟩
  have hx : x ≤ N := by
    cases site with
    | none =>
      change a.gh.st.e ≤ N
      have he := h.offsetCap
      have hN := h.rep.hN
      change 10 * (a.tab.q + 1) ≤ N at hN
      omega
    | some w => exact h.rep.hI.hx w
  have hdistance : ofst.distance N rev =
      if g.side then N - a.gh.st.hp N a.winner else a.gh.st.hp N a.winner := by
    have hcase : a.gh.st.hp N a.winner = a.gh.st.lp N (farJumpSite n site) := by rw [St.hp, hsite]
    rw [hcase, show g.side = right from hright]
    cases site with
    | none =>
      rw [show farJumpSite n none = Fin.last n from rfl, lp_last, hside]
      exact jump_approach_position hx right side
    | some w =>
      rw [show farJumpSite n (some w) = w.castSucc from rfl, lp_cast]
      rfl
  have hoffpre : JumpOffsetPre N vr rev ofst := by
    refine ⟨(keepFar F₂ (by omega) (Or.inl (by omega))).trans h.rep.rq, ?_, ?_, ?_, hx, ?_, ?_, ?_, ?_⟩
    · change 0 < s₂.reg (rDv n)
      rw [hDv₂, hDhead]
      exact hD
    · change s₂.reg (rDv n) ≤ a.tab.q
      rw [hDv₂, hDhead]
      exact h.magCap
    · have := h.rep.hz4
      change 2 * (codeQ a.gh.e + 1) ≤ Z
      omega
    · intro hv
      cases site with
      | none => exact (keepFar F₂ (by omega) (Or.inl (by omega))).trans h.rep.re
      | some w => contradiction
    · intro hv
      cases site with
      | none => contradiction
      | some w =>
        change s₂.reg (rJumpSlotMod n) = a.gh.st.xs w % s₂.reg (rDv n)
        have hh : s₁.slot w = a.gh.st.xs w := (f₁.slot w (by simp)).trans (h.rep.sl w)
        have hsw : s₂.reg (rJumpSlotMod n) = s₁.slot w % s₁.reg (rDv n) := hsmod
        rw [hsw, hh, hDv₁, hDv₂]
    · change s₂.reg (rJumpEndMod n) = N % s₂.reg (rDv n)
      rw [show N = B ^ W from hpow, hemod, hDv₁, hDv₂]
    · have hh := h.far (a.gh.st.f a.winner)
      change a.tab.q + 1 ≤ ofst.distance N rev
      rw [hdistance]
      change 2 * a.tab.q + 2 < a.gh.st.hp N a.winner ∧ 2 * a.tab.q + 2 < N - a.gh.st.hp N a.winner at hh
      split <;> omega
  have inv₂ := rm_exec_inv he₂ inv₁
  obtain ⟨s₃, ⟨f₃, _, hoff⟩, he₃⟩ := ho W M ofst s₂ inv₂ ⟨rfl, f₂.good, hoffpre⟩
  have hDv₃ := (f₃.reg 39 (by omega) (by unfold JumpOffsetWrites; omega)).trans hDv₂
  have hM₃ := (f₃.reg 68 (by omega) (by unfold JumpOffsetWrites; omega)).trans hM₂
  have hoff₃ : s₃.reg (rJumpOffset n) = a.tab.q + 1 + g.residue N := by
    rw [hoff, hdistance, hDv₂, hDhead]
    change a.tab.q + 1 +
      ((if g.side then N - a.gh.st.hp N a.winner else a.gh.st.hp N a.winner) - (a.tab.q + 1)) % D =
      a.tab.q + 1 + g.residue N
    simp [JumpGeometry.residue, JumpGeometry.side, hV, D, g, FarJumpInput.geometry]
  have F₃ := joinFar F₂ f₃ (fun i hi => by unfold JumpOffsetWrites FarJumpScratch at *; omega)
  have inv₃ := rm_exec_inv he₃ inv₂
  obtain ⟨s₄, ⟨f₄, hdiv⟩, he₄⟩ := hd W M ⟨s₃, Z⟩ s₃ inv₃
    ⟨rfl, f₃.good, h.base_bound, by rw [hDv₃, hDhead]; exact hD, hDv₃.trans hM₃.symm⟩
  have F₄ := joinFar F₃ f₄ (fun i hi => by unfold JumpFactorWrites JumpInverseWrites FarJumpScratch at *; omega)
  have hM₄ := (f₄.reg 68 (by omega) (by unfold JumpFactorWrites JumpInverseWrites; omega)).trans hM₃
  have hoff₄ := (f₄.reg 70 (by omega) (by unfold JumpFactorWrites JumpInverseWrites; omega)).trans hoff₃
  have stage : JumpSchedulePre B W M ⟨g, s₄⟩ := by
    refine ⟨⟨h.base_bound, h.modulus, (keepFar F₄ (by omega) (Or.inl (by omega))).trans h.rep.rwd,
      (keepFar F₄ (by omega) (Or.inl (by omega))).trans h.rep.re, hM₄, ?_, ?_, hdiv,
      ?_, ?_, h.driftCap, h.offsetCap, ?_, h.scale_bound⟩, h.rep.nW, ?_, ?_⟩
    · change s₄.reg (rJumpOffset n) = a.tab.q + 1 + g.residue (B ^ W)
      rw [← hpow]
      exact hoff₄
    · intro k
      have hk := k.isLt
      change (s₄.reg (rDp n k.val) : ℤ) - s₄.reg (rDn n k.val) = g.drift k
      rw [keepFar F₄ (i := 80 + 8 * k.val + 5) (by omega) (Or.inr (Or.inr (by omega))),
        keepFar F₄ (i := 80 + 8 * k.val + 6) (by omega) (Or.inr (Or.inr (by omega)))]
      exact h.drift k
    · change IsWin (B ^ W) a.tab a.gh.st a.winner
      rw [← hpow]
      exact h.winner
    · change ∀ i, 2 * a.tab.q + 2 < a.gh.st.lp (B ^ W) i ∧
        2 * a.tab.q + 2 < B ^ W - a.gh.st.lp (B ^ W) i
      rw [← hpow]
      exact h.far
    · change a.gh.st.e ≤ B ^ W
      rw [← hpow]
      have he := h.offsetCap
      have hN := h.rep.hN
      change 10 * (a.tab.q + 1) ≤ B * M at hN
      omega
    · intro k
      have hk := k.isLt
      exact (keepFar F₄ (by omega) (Or.inr (Or.inr (by omega)))).trans (h.rep.rhd k)
    · intro k
      exact (F₄.slot k (by simp)).trans (h.rep.sl k)
  have inv₄ := rm_exec_inv he₄ inv₃
  obtain ⟨s₅, ⟨f₅, hslot⟩, he₅⟩ := hs W M ⟨g, s₄⟩ s₄ inv₄
    ⟨rfl, f₄.good, stage, hsite, hright, hside⟩
  have F₅ := joinFar F₄ f₅ (fun i hi => by unfold JumpSlotWrites JumpCoeffWrites DvT FarJumpScratch at *; omega)
  have hoff₅ := (f₅.reg 70 (by omega) (by unfold JumpSlotWrites JumpCoeffWrites DvT; omega)).trans hoff₄
  have hwin₅ : s₅.reg (rWinHead n) = a.winner.val :=
    (keepFar F₅ (by omega) (Or.inr (Or.inl (by omega)))).trans h.head
  have inv₅ := rm_exec_inv he₅ inv₄
  obtain ⟨s₆, ⟨f₆, hm₆, he₆, ha₆, hheads⟩, hx₆⟩ := hc W M ⟨s₅, Z⟩ s₅ inv₅ ⟨rfl, f₅.good⟩
  have keep (i : ℕ) (hi : i < Rn n) (hI : i < 24) (hc : ¬ JumpCommitWrites n site i) :
      s₆.reg (rg n i) = a.entry.reg (rg n i) :=
    (f₆.reg i hi hc).trans (keepFar F₅ hi (Or.inl hI))
  have hv : a.tab.Valid := codeTab_valid _ _ h.rep.hq0
  obtain ⟨hJump, _⟩ := jump_spec hv h.rep.hN h.rep.hI h.phase h.anchor_far h.slots_far h.winner
  refine ⟨s₆, ⟨f₆.good, ?_, hm₆, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h.rep.hq0, h.rep.hz1, h.rep.hz2, h.rep.hz3, h.rep.hz4, h.rep.hN, hJump⟩,
    RMExec.seq he₁ (RMExec.seq he₂ (RMExec.seq he₃ (RMExec.seq he₄ (RMExec.seq he₅ hx₆))))⟩
  · exact (keep 0 (by omega) (by omega) (by unfold JumpCommitWrites; omega)).trans h.rep.rs
  · exact he₆.trans hoff₅
  · have he : (a.gh.st.jump N a.tab a.winner).α = right := hright
    rw [he]
    exact ha₆
  · exact (keep 4 (by omega) (by omega) (by unfold JumpCommitWrites; omega)).trans h.rep.re0
  · exact (keep 5 (by omega) (by omega) (by unfold JumpCommitWrites; omega)).trans h.rep.rq
  · exact (keep 6 (by omega) (by omega) (by unfold JumpCommitWrites; omega)).trans h.rep.rwd
  · intro k
    rw [hheads k]
    have old (i : Fin (n + 1)) :
        s₅.reg (rHd n i.val) = (a.gh.st.f.symm i).val := by
      have hi := i.isLt
      exact (keepFar F₅ (by omega) (Or.inr (Or.inr (by omega)))).trans (h.rep.rhd i)
    have eq : ((a.gh.st.jump N a.tab a.winner).f.symm k) =
        a.gh.st.f.symm (Equiv.swap (farJumpSite n site) (Fin.last n) k) := by
      change a.gh.st.f.symm ((Equiv.swap (a.gh.st.f a.winner) (Fin.last n)).symm k) = _
      rw [hsite]
      apply congrArg a.gh.st.f.symm
      apply (Equiv.swap (farJumpSite n site) (Fin.last n)).injective
      rw [Equiv.apply_symm_apply, Equiv.swap_apply_self]
    rw [eq]
    cases site with
    | none =>
      change s₅.reg (rHd n k.val) = (a.gh.st.f.symm (Equiv.swap (Fin.last n) (Fin.last n) k)).val
      simpa [Equiv.swap_self] using old k
    | some c =>
      have hc : c.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last c).ne
      by_cases hl : k = Fin.last n
      · subst k
        change a.gh.st.f a.winner = c.castSucc at hsite
        have hw := a.gh.st.f.symm_apply_apply a.winner
        rw [hsite] at hw
        simp [JumpCommitInput.headAt, farJumpSite, Equiv.swap_apply_right, hwin₅, hw]
      · by_cases he : k = c.castSucc
        · subst k
          simpa [JumpCommitInput.headAt, farJumpSite, hc, Equiv.swap_apply_left] using old (Fin.last n)
        · simpa [JumpCommitInput.headAt, farJumpSite, hl, he, Equiv.swap_apply_of_ne_of_ne he hl] using old k
  · intro k
    rw [f₆.slot k (by simp), hslot k]
    unfold JumpScheduleInput.target St.jump
    change jNew (B ^ W) a.tab a.gh.st a.winner
        (a.gh.st.f.symm (site.elim k.castSucc (fun w => if k = w then Fin.last n else k.castSucc))) =
      jNew N a.tab a.gh.st a.winner (a.gh.st.f.symm (Equiv.swap (a.gh.st.f a.winner) (Fin.last n) k.castSucc))
    have hNpow : N = B ^ W := hpow
    rw [← hNpow, hsite]
    cases site with
    | none => simp [farJumpSite, Equiv.swap_self]
    | some w =>
      by_cases hh : k = w
      · subst k
        simp [farJumpSite, Equiv.swap_apply_left]
      · have hh' : k.castSucc ≠ w.castSucc := (Fin.castSucc_injective _).ne hh
        simp [farJumpSite, hh, Equiv.swap_apply_of_ne_of_ne hh' (Fin.castSucc_lt_last k).ne]


private def SelectedJump (B W M : ℕ) (a : FarJumpInput n) (s : RMState (Rn n) n) : Prop :=
  s = a.entry ∧ FarJumpPre B W M a

private def Jumped (B W M : ℕ) (a : FarJumpInput n) (s : RMState (Rn n) n) : Prop :=
  Rep n W a.gh.Z a.gh.e (B * M) (a.gh.st.jump (B * M) a.tab a.winner) s

private theorem jumpSwitch (B : ℕ) {P : ℕ → ℕ → FarJumpInput n → RMState (Rn n) n → Prop}
    (sel : Fin (Rn n)) (K : ℕ) (p : (registerEnv n).Plain sel) (hne : rFl n ≠ sel)
    (hP : ∀ W M a s, P W M a s → SelectedJump B W M a s)
    (hW : ∀ W M a s, P W M a s → K ≤ W)
    (hk : ∀ W M a s, P W M a s → s.reg sel < K)
    (branches : ∀ i < K,
      RT B (fun W M a s => P W M a s ∧ s.reg sel = i) (Jumped B)) : RT B P (Jumped B) := by
  refine RT.mono (RT.switch0 (registerEnv n) (rFl n) sel K
    (fun W M a s _ hp => hW W M a s hp) p (plain_fl n) hne (by change 5 ≤ 12; decide)
    ?_ ?_ branches) (fun W M a s _ hp => ⟨hp, hk W M a s hp⟩) (fun _ _ _ _ _ hq => hq)
  · intro W M a s hs hp
    obtain ⟨rfl, h⟩ := hP W M a s hp
    exact h.rep.good.hc
  · intro W M a s hs hp
    obtain ⟨rfl, h⟩ := hP W M a s hp
    exact h.rep.good.hf

private theorem jumpDirection (B : ℕ) (hB : B.Prime) (hn : 0 < n)
    (head : Fin (n + 1)) (site : Option (Fin n)) (side : Bool) :
    RT (S := n) B
      (fun W M (a : FarJumpInput n) s => SelectedJump B W M a s ∧ a.winner = head ∧
        a.gh.st.f a.winner = farJumpSite n site ∧ a.gh.st.α = side)
      (Jumped B) := by
  have hh := head.isLt
  let e : Ex (Rn n) := .sub (.reg (rDp n head.val)) (.reg (rDn n head.val))
  refine RT.ifE0 (registerEnv n) (rFl n) e ?_ (by change 4 ≤ 12; decide) (by change 1 ≤ 12; decide)
    (plain_fl n) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp [e, Ex.regs] at hr
    rcases hr with rfl | rfl <;> exact plain_arr (by omega) (by omega)
  · simp only [e, Ex.regs, List.mem_append, List.mem_singleton, not_or]
    exact ⟨rg_ne (by omega) (by omega) (by omega), rg_ne (by omega) (by omega) (by omega)⟩
  · rintro W M a s hs ⟨⟨rfl, hp⟩, _, _, _⟩
    exact ⟨hp.rep.good.hc, hs.1 _, hs.1 _⟩
  · rintro W M a s hs ⟨⟨rfl, hp⟩, _, _, _⟩
    exact hp.rep.good.hf
  · refine RT.mono (farJumpAt B hB hn head site false side) ?_ (fun _ _ _ _ _ h => h)
    rintro W M a s hs ⟨⟨⟨rfl, hp⟩, hhead, hsite, hside⟩, hz⟩
    have hd : (a.entry.reg (rDp n head.val) : ℤ) - a.entry.reg (rDn n head.val) =
        a.geometry.drift a.winner := by
      rw [← hhead]
      exact hp.drift a.winner
    change a.entry.reg (rDp n head.val) - a.entry.reg (rDn n head.val) = 0 at hz
    refine ⟨rfl, hp, hhead, hsite, ?_, hside⟩
    change decide (0 < a.geometry.drift a.winner) = false
    exact decide_eq_false (by omega)
  · refine RT.mono (farJumpAt B hB hn head site true side) ?_ (fun _ _ _ _ _ h => h)
    rintro W M a s hs ⟨⟨⟨rfl, hp⟩, hhead, hsite, hside⟩, hz⟩
    have hd : (a.entry.reg (rDp n head.val) : ℤ) - a.entry.reg (rDn n head.val) =
        a.geometry.drift a.winner := by
      rw [← hhead]
      exact hp.drift a.winner
    change 0 < a.entry.reg (rDp n head.val) - a.entry.reg (rDn n head.val) at hz
    refine ⟨rfl, hp, hhead, hsite, ?_, hside⟩
    change decide (0 < a.geometry.drift a.winner) = true
    exact decide_eq_true (by omega)

private theorem jumpOldSide (B : ℕ) (hB : B.Prime) (hn : 0 < n)
    (head : Fin (n + 1)) (site : Option (Fin n)) :
    RT (S := n) B
      (fun W M (a : FarJumpInput n) s => SelectedJump B W M a s ∧ a.winner = head ∧
        a.gh.st.f a.winner = farJumpSite n site)
      (Jumped B) := by
  refine jumpSwitch B (rAl n) 2 (plain_lt (by omega))
    (rg_ne (by omega) (by omega) (by omega)) (fun _ _ _ _ hp => hp.1) ?_ ?_ ?_
  · rintro W M a s ⟨⟨rfl, hp⟩, _, _⟩
    have := hp.rep.good.hZ
    have := hp.rep.zW
    omega
  · rintro W M a s ⟨⟨rfl, hp⟩, _, _⟩
    rw [hp.rep.ral]
    split <;> decide
  · intro i hi
    refine RT.mono (jumpDirection B hB hn head site (decide (i = 1))) ?_ (fun _ _ _ _ _ h => h)
    rintro W M a s hs ⟨⟨⟨rfl, hp⟩, hh, hl⟩, hr⟩
    refine ⟨⟨rfl, hp⟩, hh, hl, ?_⟩
    rw [hp.rep.ral] at hr
    cases hside : a.gh.st.α
    · simp [hside] at hr
      subst i
      rfl
    · simp [hside] at hr
      subst i
      rfl

private theorem jumpReadLocation (B : ℕ) (hB : B.Prime) (hn : 0 < n) (head : Fin (n + 1)) :
    RT (S := n) B
      (fun W M (a : FarJumpInput n) s => SelectedJump B W M a s ∧ a.winner = head)
      (Jumped B) := by
  refine jumpSwitch B (rWinLoc n) (n + 1) (plain_ge (by omega) (by omega))
    (rg_ne (by omega) (by omega) (by omega)) (fun _ _ _ _ hp => hp.1) ?_ ?_ ?_
  · rintro W M a s ⟨⟨rfl, hp⟩, _⟩
    exact hp.rep.nW
  · rintro W M a s ⟨⟨rfl, hp⟩, _⟩
    rw [hp.location]
    exact (a.gh.st.f a.winner).isLt
  · intro i hi
    let site : Option (Fin n) := if h : i < n then some ⟨i, h⟩ else none
    have hval : (farJumpSite n site).val = i := by
      unfold site
      split
      · rfl
      · change n = i
        omega
    refine RT.mono (jumpOldSide B hB hn head site) ?_ (fun _ _ _ _ _ h => h)
    rintro W M a s hs ⟨⟨⟨rfl, hp⟩, he⟩, hr⟩
    refine ⟨⟨rfl, hp⟩, he, Fin.ext ?_⟩
    rw [hval, ← hr]
    exact hp.location.symm

private theorem selectedJumpExec (B : ℕ) (hB : B.Prime) (hn : 0 < n) :
    RT (S := n) B (SelectedJump B) (Jumped B) := by
  refine jumpSwitch B (rWinHead n) (n + 1) (plain_ge (by omega) (by omega))
    (rg_ne (by omega) (by omega) (by omega)) (fun _ _ _ _ hp => hp) ?_ ?_ ?_
  · rintro W M a s ⟨rfl, hp⟩
    exact hp.rep.nW
  · rintro W M a s ⟨rfl, hp⟩
    rw [hp.head]
    exact a.winner.isLt
  · intro i hi
    refine RT.mono (jumpReadLocation B hB hn ⟨i, hi⟩) ?_ (fun _ _ _ _ _ h => h)
    rintro W M a s hs ⟨⟨rfl, hp⟩, hr⟩
    exact ⟨⟨rfl, hp⟩, Fin.ext (hp.head.symm.trans hr)⟩

/-- Execute the winner selected in the register file, without choosing a program from ghost data. -/
theorem farJumpReg (B : ℕ) (hB : B.Prime) (hn : 0 < n) :
    RT (S := n) B
      (fun W M (a : FarJumpInput n) s => s = a.entry ∧ FarJumpPre B W M a)
      (fun W M a s => Rep n W a.gh.Z a.gh.e (B * M) (a.gh.st.jump (B * M) a.tab a.winner) s) :=
  selectedJumpExec B hB hn


end Agafonov.Holzer.Alg
