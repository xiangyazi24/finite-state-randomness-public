module
public import Agafonov.Holzer.UnaryPass
@[expose] public section

/-!
# Digit passes driven by a transducer (Theorem 17, register layer)

A transducer `δ` maps (carry, digit of `x1`, digit of `x2`) to (new carry, output digit of
slot 1, output digit of slot 2).  If the core command of a pass realises `δ` on registers
(`Core2`), then the pass `pass2` rewrites the two slots by the transducer's output stream,
and the carry register ends at the last state of the stream.  The one-slot version is
`pass1_trans`.
-/

namespace Agafonov.Holzer

open Finset Aff Classical

variable {R S B W M : ℕ}

local notation "upd" => Function.update

/-- State stream of a two-input transducer. -/
def trSt (δ : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (B x1 x2 c0 : ℕ) : ℕ → ℕ
  | 0 => c0
  | l + 1 => (δ (trSt δ B x1 x2 c0 l) (dg B x1 l) (dg B x2 l)).1

def trO1 (δ : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (B x1 x2 c0 l : ℕ) : ℕ :=
  (δ (trSt δ B x1 x2 c0 l) (dg B x1 l) (dg B x2 l)).2.1

def trO2 (δ : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (B x1 x2 c0 l : ℕ) : ℕ :=
  (δ (trSt δ B x1 x2 c0 l) (dg B x1 l) (dg B x2 l)).2.2

/-- State stream of a one-input transducer. -/
def trSt1 (δ : ℕ → ℕ → ℕ × ℕ) (B x c0 : ℕ) : ℕ → ℕ
  | 0 => c0
  | l + 1 => (δ (trSt1 δ B x c0 l) (dg B x l)).1

def trO (δ : ℕ → ℕ → ℕ × ℕ) (B x c0 l : ℕ) : ℕ :=
  (δ (trSt1 δ B x c0 l) (dg B x l)).2

/-- The core command realises the transducer `δ` on registers, preserving the invariant. -/
def Core2 (B W M : ℕ) (core : RMCmd R S) (cnt d1 d2 e1 e2 c : Fin R) (T : Finset (Fin R))
    (δ : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ) (Inv : (Fin R → ℕ) → Prop) : Prop :=
  ∀ (ρ : Fin R → ℕ) (a b : ℕ), Inv ρ → a < B → b < B →
    ∃ y, registerRun B W M core (upd (upd (upd ρ cnt (ρ cnt - 1)) d1 a) d2 b) y ∧
      y c = (δ (ρ c) a b).1 ∧ y e1 = (δ (ρ c) a b).2.1 ∧ y e2 = (δ (ρ c) a b).2.2 ∧
      (∀ r, r ∉ T → y r = (upd (upd (upd ρ cnt (ρ cnt - 1)) d1 a) d2 b) r) ∧
      Inv (upd (upd y e1 0) e2 0)

def Core1 (B W M : ℕ) (core : RMCmd R S) (cnt d e c : Fin R) (T : Finset (Fin R))
    (δ : ℕ → ℕ → ℕ × ℕ) (Inv : (Fin R → ℕ) → Prop) : Prop :=
  ∀ (ρ : Fin R → ℕ) (a : ℕ), Inv ρ → a < B →
    ∃ y, registerRun B W M core (upd (upd ρ cnt (ρ cnt - 1)) d a) y ∧
      y c = (δ (ρ c) a).1 ∧ y e = (δ (ρ c) a).2 ∧
      (∀ r, r ∉ T → y r = (upd (upd ρ cnt (ρ cnt - 1)) d a) r) ∧
      Inv (upd y e 0)

section two

variable {core : RMCmd R S} {cnt d1 d2 e1 e2 c : Fin R} {T : Finset (Fin R)}
  {δ : ℕ → ℕ → ℕ → ℕ × ℕ × ℕ} {Inv : (Fin R → ℕ) → Prop}

/-- The register state before round `l`, chosen by the core specification. -/
noncomputable def trRho2 (hcore : Core2 B W M core cnt d1 d2 e1 e2 c T δ Inv)
    (hB : 0 < B) (x1 x2 : ℕ) (ρ0 : Fin R → ℕ) : ℕ → Fin R → ℕ
  | 0 => ρ0
  | l + 1 =>
    if h : Inv (trRho2 hcore hB x1 x2 ρ0 l) then
      upd (upd (Classical.choose (hcore (trRho2 hcore hB x1 x2 ρ0 l) (dg B x1 l) (dg B x2 l) h
        (dg_lt hB x1 l) (dg_lt hB x2 l))) e1 0) e2 0
    else trRho2 hcore hB x1 x2 ρ0 l

theorem trRho2_step (hcore : Core2 B W M core cnt d1 d2 e1 e2 c T δ Inv)
    (hB : 0 < B) (x1 x2 : ℕ) (ρ0 : Fin R → ℕ) (l : ℕ) (hI : Inv (trRho2 hcore hB x1 x2 ρ0 l)) :
    ∃ y, registerRun B W M core (upd (upd (upd (trRho2 hcore hB x1 x2 ρ0 l) cnt
        (trRho2 hcore hB x1 x2 ρ0 l cnt - 1)) d1 (dg B x1 l)) d2 (dg B x2 l)) y ∧
      y c = (δ (trRho2 hcore hB x1 x2 ρ0 l c) (dg B x1 l) (dg B x2 l)).1 ∧
      y e1 = (δ (trRho2 hcore hB x1 x2 ρ0 l c) (dg B x1 l) (dg B x2 l)).2.1 ∧
      y e2 = (δ (trRho2 hcore hB x1 x2 ρ0 l c) (dg B x1 l) (dg B x2 l)).2.2 ∧
      (∀ r, r ∉ T → y r = (upd (upd (upd (trRho2 hcore hB x1 x2 ρ0 l) cnt
        (trRho2 hcore hB x1 x2 ρ0 l cnt - 1)) d1 (dg B x1 l)) d2 (dg B x2 l)) r) ∧
      Inv (upd (upd y e1 0) e2 0) ∧
      trRho2 hcore hB x1 x2 ρ0 (l + 1) = upd (upd y e1 0) e2 0 := by
  have hsp := Classical.choose_spec (hcore (trRho2 hcore hB x1 x2 ρ0 l) (dg B x1 l)
    (dg B x2 l) hI (dg_lt hB x1 l) (dg_lt hB x2 l))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsp
  refine ⟨_, h1, h2, h3, h4, h5, h6, ?_⟩
  simp only [trRho2]
  rw [dite_eq_left hI]

theorem trRho2_spec (hcore : Core2 B W M core cnt d1 d2 e1 e2 c T δ Inv)
    (hB : 0 < B) (x1 x2 : ℕ) (ρ0 : Fin R → ℕ)
    (he1 : e1 ∈ T) (he2 : e2 ∈ T) (hcnT : cnt ∉ T) (hcd1 : cnt ≠ d1) (hcd2 : cnt ≠ d2)
    (hce1 : c ≠ e1) (hce2 : c ≠ e2) {w : ℕ} (hI : Inv ρ0) (hcnt : ρ0 cnt = w) :
    ∀ l ≤ w, Inv (trRho2 hcore hB x1 x2 ρ0 l) ∧ trRho2 hcore hB x1 x2 ρ0 l cnt = w - l ∧
      trRho2 hcore hB x1 x2 ρ0 l c = trSt δ B x1 x2 (ρ0 c) l ∧
      (∀ r, r ∉ T → r ≠ cnt → r ≠ d1 → r ≠ d2 → trRho2 hcore hB x1 x2 ρ0 l r = ρ0 r) := by
  have hce1' : cnt ≠ e1 := fun h => hcnT (h ▸ he1)
  have hce2' : cnt ≠ e2 := fun h => hcnT (h ▸ he2)
  intro l
  induction l with
  | zero =>
    intro _
    exact ⟨hI, by simpa [trRho2] using hcnt, rfl, fun _ _ _ _ _ => rfl⟩
  | succ l ih =>
    intro hl
    obtain ⟨hIl, hcl, hcc, hfr⟩ := ih (by omega)
    obtain ⟨y, _, hyc, _, _, hyf, hyI, hnext⟩ := trRho2_step hcore hB x1 x2 ρ0 l hIl
    rw [hnext]
    refine ⟨hyI, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne hce2', Function.update_of_ne hce1', hyf cnt hcnT]
      simp [hcd1, hcd2, hcl]
      omega
    · rw [Function.update_of_ne hce2, Function.update_of_ne hce1, hyc, hcc]
      rfl
    · intro r hr hrc hr1 hr2
      have hre1 : r ≠ e1 := fun h => hr (h ▸ he1)
      have hre2 : r ≠ e2 := fun h => hr (h ▸ he2)
      rw [Function.update_of_ne hre2, Function.update_of_ne hre1, hyf r hr]
      simp [hrc, hr1, hr2]
      exact hfr r hr hrc hr1 hr2

theorem pass2_trans (j1 j2 : Fin S) (hcore : Core2 B W M core cnt d1 d2 e1 e2 c T δ Inv)
    (hδ1 : ∀ s a b, a < B → b < B → (δ s a b).2.1 < B)
    (hδ2 : ∀ s a b, a < B → b < B → (δ s a b).2.2 < B)
    (he1 : e1 ∈ T) (he2 : e2 ∈ T) (hcnT : cnt ∉ T) (hcd1 : cnt ≠ d1) (hcd2 : cnt ≠ d2)
    (hce1 : c ≠ e1) (hce2 : c ≠ e2)
    {w x1 x2 : ℕ} (hj : j1 ≠ j2) (he : e1 ≠ e2) (hB : 2 ≤ B) (hw : 0 < w)
    (hM : M = B ^ (w - 1)) (hx1 : x1 < B ^ w) (hx2 : x2 < B ^ w) (hBW : B ≤ W)
    (ρ0 : Fin R → ℕ) (hI : Inv ρ0) (hcnt : ρ0 cnt = w)
    (slot : Fin S → ℕ) (hs1 : slot j1 = x1) (hs2 : slot j2 = x2) :
    ∃ ρf : Fin R → ℕ, Inv ρf ∧ ρf c = trSt δ B x1 x2 (ρ0 c) w ∧ ρf cnt = 0 ∧
      (∀ r, r ∉ T → r ≠ cnt → r ≠ d1 → r ≠ d2 → ρf r = ρ0 r) ∧
      RMExec B W M (pass2 j1 j2 cnt d1 d2 e1 e2 core) ⟨ρ0, slot⟩
        ⟨ρf, upd (upd slot j1 (∑ l ∈ range w, trO1 δ B x1 x2 (ρ0 c) l * B ^ l)) j2
          (∑ l ∈ range w, trO2 δ B x1 x2 (ρ0 c) l * B ^ l)⟩ := by
  have hB0 : 0 < B := by omega
  have hsp := trRho2_spec hcore hB0 x1 x2 ρ0 he1 he2 hcnT hcd1 hcd2 hce1 hce2 hI hcnt
  obtain ⟨hIw, hcw, hccw, hfw⟩ := hsp w le_rfl
  refine ⟨trRho2 hcore hB0 x1 x2 ρ0 w, hIw, hccw, by simp [hcw], hfw, ?_⟩
  have key := pass2_exec (B := B) (W := W) (M := M) j1 j2 cnt d1 d2 e1 e2 core hj he hB hw hM
    hx1 hx2 hBW (trRho2 hcore hB0 x1 x2 ρ0) (trO1 δ B x1 x2 (ρ0 c)) (trO2 δ B x1 x2 (ρ0 c))
    (fun l => hδ1 _ _ _ (dg_lt hB0 x1 l) (dg_lt hB0 x2 l))
    (fun l => hδ2 _ _ _ (dg_lt hB0 x1 l) (dg_lt hB0 x2 l))
    (fun l hl => (hsp l hl).2.1) ?_ slot hs1 hs2
  · exact key
  · intro l hl
    obtain ⟨hIl, hcl, hcc, _⟩ := hsp l hl.le
    obtain ⟨y, hrun, _, hy1, hy2, _, _, hnext⟩ := trRho2_step hcore hB0 x1 x2 ρ0 l hIl
    refine ⟨y, ?_, ?_, ?_, hnext⟩
    · have : trRho2 hcore hB0 x1 x2 ρ0 l cnt - 1 = w - (l + 1) := by rw [hcl]; omega
      rw [this] at hrun
      exact hrun
    · rw [hy1, hcc]; rfl
    · rw [hy2, hcc]; rfl

end two

section one

variable {core : RMCmd R S} {cnt d e c : Fin R} {T : Finset (Fin R)}
  {δ : ℕ → ℕ → ℕ × ℕ} {Inv : (Fin R → ℕ) → Prop}

noncomputable def trRho1 (hcore : Core1 B W M core cnt d e c T δ Inv)
    (hB : 0 < B) (x : ℕ) (ρ0 : Fin R → ℕ) : ℕ → Fin R → ℕ
  | 0 => ρ0
  | l + 1 =>
    if h : Inv (trRho1 hcore hB x ρ0 l) then
      upd (Classical.choose (hcore (trRho1 hcore hB x ρ0 l) (dg B x l) h (dg_lt hB x l))) e 0
    else trRho1 hcore hB x ρ0 l

theorem trRho1_step (hcore : Core1 B W M core cnt d e c T δ Inv)
    (hB : 0 < B) (x : ℕ) (ρ0 : Fin R → ℕ) (l : ℕ) (hI : Inv (trRho1 hcore hB x ρ0 l)) :
    ∃ y, registerRun B W M core (upd (upd (trRho1 hcore hB x ρ0 l) cnt
        (trRho1 hcore hB x ρ0 l cnt - 1)) d (dg B x l)) y ∧
      y c = (δ (trRho1 hcore hB x ρ0 l c) (dg B x l)).1 ∧
      y e = (δ (trRho1 hcore hB x ρ0 l c) (dg B x l)).2 ∧
      (∀ r, r ∉ T → y r = (upd (upd (trRho1 hcore hB x ρ0 l) cnt
        (trRho1 hcore hB x ρ0 l cnt - 1)) d (dg B x l)) r) ∧
      Inv (upd y e 0) ∧ trRho1 hcore hB x ρ0 (l + 1) = upd y e 0 := by
  have hsp := Classical.choose_spec (hcore (trRho1 hcore hB x ρ0 l) (dg B x l) hI
    (dg_lt hB x l))
  obtain ⟨h1, h2, h3, h4, h5⟩ := hsp
  refine ⟨_, h1, h2, h3, h4, h5, ?_⟩
  simp only [trRho1]
  rw [dite_eq_left hI]

theorem trRho1_spec (hcore : Core1 B W M core cnt d e c T δ Inv)
    (hB : 0 < B) (x : ℕ) (ρ0 : Fin R → ℕ)
    (he : e ∈ T) (hcnT : cnt ∉ T) (hcd : cnt ≠ d) (hce : c ≠ e)
    {w : ℕ} (hI : Inv ρ0) (hcnt : ρ0 cnt = w) :
    ∀ l ≤ w, Inv (trRho1 hcore hB x ρ0 l) ∧ trRho1 hcore hB x ρ0 l cnt = w - l ∧
      trRho1 hcore hB x ρ0 l c = trSt1 δ B x (ρ0 c) l ∧
      (∀ r, r ∉ T → r ≠ cnt → r ≠ d → trRho1 hcore hB x ρ0 l r = ρ0 r) := by
  have hce' : cnt ≠ e := fun h => hcnT (h ▸ he)
  intro l
  induction l with
  | zero =>
    intro _
    exact ⟨hI, by simpa [trRho1] using hcnt, rfl, fun _ _ _ _ => rfl⟩
  | succ l ih =>
    intro hl
    obtain ⟨hIl, hcl, hcc, hfr⟩ := ih (by omega)
    obtain ⟨y, _, hyc, _, hyf, hyI, hnext⟩ := trRho1_step hcore hB x ρ0 l hIl
    rw [hnext]
    refine ⟨hyI, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne hce', hyf cnt hcnT]
      simp [hcd, hcl]
      omega
    · rw [Function.update_of_ne hce, hyc, hcc]
      rfl
    · intro r hr hrc hr1
      have hre : r ≠ e := fun h => hr (h ▸ he)
      rw [Function.update_of_ne hre, hyf r hr]
      simp [hrc, hr1]
      exact hfr r hr hrc hr1

theorem pass1_trans (j : Fin S) (hcore : Core1 B W M core cnt d e c T δ Inv)
    (hδ : ∀ s a, a < B → (δ s a).2 < B)
    (he : e ∈ T) (hcnT : cnt ∉ T) (hcd : cnt ≠ d) (hce : c ≠ e)
    {w x : ℕ} (hB : 2 ≤ B) (hw : 0 < w)
    (hM : M = B ^ (w - 1)) (hx : x < B ^ w) (hBW : B ≤ W)
    (ρ0 : Fin R → ℕ) (hI : Inv ρ0) (hcnt : ρ0 cnt = w)
    (slot : Fin S → ℕ) (hs : slot j = x) :
    ∃ ρf : Fin R → ℕ, Inv ρf ∧ ρf c = trSt1 δ B x (ρ0 c) w ∧ ρf cnt = 0 ∧
      (∀ r, r ∉ T → r ≠ cnt → r ≠ d → ρf r = ρ0 r) ∧
      RMExec B W M (pass1 j cnt d e core) ⟨ρ0, slot⟩
        ⟨ρf, upd slot j (∑ l ∈ range w, trO δ B x (ρ0 c) l * B ^ l)⟩ := by
  have hB0 : 0 < B := by omega
  have hsp := trRho1_spec hcore hB0 x ρ0 he hcnT hcd hce hI hcnt
  obtain ⟨hIw, hcw, hccw, hfw⟩ := hsp w le_rfl
  refine ⟨trRho1 hcore hB0 x ρ0 w, hIw, hccw, by simp [hcw], hfw, ?_⟩
  have key := pass1_exec (B := B) (W := W) (M := M) j cnt d e core hB hw hM hx hBW
    (trRho1 hcore hB0 x ρ0) (trO δ B x (ρ0 c))
    (fun l => hδ _ _ (dg_lt hB0 x l))
    (fun l hl => (hsp l hl).2.1) ?_ slot hs
  · exact key
  · intro l hl
    obtain ⟨hIl, hcl, hcc, _⟩ := hsp l hl.le
    obtain ⟨y, hrun, _, hy, _, _, hnext⟩ := trRho1_step hcore hB0 x ρ0 l hIl
    refine ⟨y, ?_, ?_, hnext⟩
    · have : trRho1 hcore hB0 x ρ0 l cnt - 1 = w - (l + 1) := by rw [hcl]; omega
      rw [this] at hrun
      exact hrun
    · rw [hy, hcc]; rfl

end one

end Agafonov.Holzer
