module
public import Agafonov.Closing.Holzer2.BussRulerMove
public import Agafonov.Closing.Holzer2.BussTapeEmbed
@[expose] public section

/-!
# Moving a Buss head with a saved length ruler

Holzer (2002), Lemma 7, and Buss (1987), Sections 2–3.
The movement routine reads the ruler on a chosen tape, leaving the
oracle address and all other tape contents intact.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer Agafonov.Holzer.Logspace

noncomputable section

abbrev localRulerMove {t : ℕ} (C : ℕ) (dst : Fin (t + 2)) (dir : Move) :
    BussRoutine 1 t (bussRulerMove C dst dir).control :=
  BussRoutine.ofMachine (bussRulerMove C dst dir)

abbrev mountedRulerSwap {t : ℕ} (saved : Fin (t + 2)) :
    Fin (t + 2) ↪ Fin (t + 2) :=
  (Equiv.swap 0 saved).toEmbedding

/-- The ruler movement routine with its local tape zero on the saved tape. -/
abbrev bussMountedRulerMove {t : ℕ} (saved : Fin (t + 2)) (C : ℕ)
    (dst : Fin (t + 2)) (dir : Move) : BussRoutine 1 t (bussRulerMove C dst dir).control :=
  (localRulerMove C dst dir).embedTapes (mountedRulerSwap saved)

/-- Enter the mounted movement at the supplied tape placement. -/
def bussMountedRulerMoveEntry {t : ℕ} (saved : Fin (t + 2)) (C : ℕ)
    (dst : Fin (t + 2)) (dir : Move) (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) :
    HolzerLogtimeConfig (bussMountedRulerMove saved C dst dir).toMachine :=
  ⟨(bussMountedRulerMove saved C dst dir).start none, heads, cells⟩

/-- The chosen head has moved by the ruler exponent plus the fixed allowance. -/
def bussMountedRulerMoveExit {t : ℕ} (saved : Fin (t + 2)) (C : ℕ)
    (dst : Fin (t + 2)) (dir : Move) (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) (e : ℕ) :
    HolzerLogtimeConfig (bussMountedRulerMove saved C dst dir).toMachine :=
  ⟨(bussRulerMoveExit C dst dir heads cells e).state,
    Function.update heads dst (bussRulerMovePosition dir (e + C) (heads dst)), cells⟩

private theorem mountedRulerEmbed_eq {t : ℕ} (saved : Fin (t + 2)) (C : ℕ)
    (dst : Fin (t + 2)) (dir : Move)
    (z : HolzerLogtimeConfig (bussRulerMove C dst dir))
    (head : Fin (t + 2) → ℕ) (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (target : HolzerLogtimeConfig (bussMountedRulerMove saved C dst dir).toMachine)
    (hs : z.state = target.state) (hh : ∀ i, z.head i = target.head (mountedRulerSwap saved i))
    (hc : ∀ i, z.cells i = target.cells (mountedRulerSwap saved i)) :
    bussTapeEmbedConfig (localRulerMove C dst dir) (mountedRulerSwap saved) z head cells = target := by
  have hsurj : Function.Surjective (mountedRulerSwap saved) := (Equiv.swap 0 saved).surjective
  apply bussConfig_eq hs
  · funext j
    obtain ⟨i, rfl⟩ := hsurj j
    exact (bussTapeEmbedConfig_image (localRulerMove C dst dir) (mountedRulerSwap saved)
      z head cells i).1.trans (hh i)
  · funext j
    obtain ⟨i, rfl⟩ := hsurj j
    exact (bussTapeEmbedConfig_image (localRulerMove C dst dir) (mountedRulerSwap saved)
      z head cells i).2.trans (hc i)

/-- The mounted ruler move takes `2 * e + C + 5` steps and exits blocked.
Its selected destination is distinct from the oracle and saved ruler tapes. -/
theorem bussMountedRulerMove_run {t : ℕ} (saved : Fin (t + 2)) (C : ℕ)
    (dst : Fin (t + 2)) (dir : Move) (hd₀ : dst ≠ 0) (hds : dst ≠ saved)
    (w : List Bool) (time e : ℕ) (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1))
    (hh : heads saved = e + 1) (hc : cells saved = bussRulerIndexTape e) :
    bussContinue (bussMountedRulerMove saved C dst dir).toMachine w time
      (some (bussMountedRulerMoveEntry saved C dst dir heads cells)) (2 * e + C + 5) =
      some (bussMountedRulerMoveExit saved C dst dir heads cells e) ∧
    holzerLogtimeAction (bussMountedRulerMove saved C dst dir).toMachine w (time + (2 * e + C + 5))
      (bussMountedRulerMoveExit saved C dst dir heads cells e) = none := by
  let F := localRulerMove C dst dir
  let E := mountedRulerSwap saved
  let head' := fun i => heads (E i)
  let cells' := fun i => cells (E i)
  let first := bussRulerMoveEntry C dst dir head' cells'
  let last := bussRulerMoveExit C dst dir head' cells' e
  have he₀ : E 0 = saved := Equiv.swap_apply_left _ _
  have hed : E dst = dst := Equiv.swap_apply_of_ne_of_ne hd₀ hds
  have hlocal : bussContinue F.toMachine w time (some first) (2 * e + C + 5) = some last :=
    bussRulerMove_run C dst dir w e head' cells' (by change cells (E 0) = _; rw [he₀, hc])
      time hd₀ (by change heads (E 0) = _; rw [he₀, hh])
  have hstop : holzerLogtimeAction F.toMachine w (time + (2 * e + C + 5)) last = none :=
    bussRulerMove_exit_blocked C dst dir w e head' cells' (time + (2 * e + C + 5))
  have hi : bussTapeEmbedConfig F E first heads cells =
      bussMountedRulerMoveEntry saved C dst dir heads cells :=
    mountedRulerEmbed_eq saved C dst dir first heads cells _ rfl (fun _ => rfl) (fun _ => rfl)
  have ho : bussTapeEmbedConfig F E last heads cells =
      bussMountedRulerMoveExit saved C dst dir heads cells e := by
    apply mountedRulerEmbed_eq saved C dst dir last heads cells _ rfl _ (fun _ => rfl)
    intro i
    change Function.update head' dst (bussRulerMovePosition dir (e + C) (head' dst)) i =
      Function.update heads dst (bussRulerMovePosition dir (e + C) (heads dst)) (E i)
    by_cases h : i = dst
    · subst i
      simp only [hed, Function.update_self, head']
    · have hei : E i ≠ dst := fun hi => h (E.injective (hi.trans hed.symm))
      rw [Function.update_of_ne h, Function.update_of_ne hei]
  have hno : E 0 = 0 ∨ ∀ s, F.query s = false := Or.inr (fun _ => rfl)
  have hr := bussTapeEmbed_continue_of_query F E hno w time (2 * e + C + 5) (some first) heads cells
  rw [hlocal] at hr
  change _ = some (bussTapeEmbedConfig F E last heads cells) at hr
  rw [ho] at hr
  have hb := (bussTapeEmbed_blocked_of_query F E hno w (time + (2 * e + C + 5))
    last heads cells).mpr hstop
  refine ⟨?_, by rwa [ho] at hb⟩
  change bussContinue (F.embedTapes E).toMachine w time
    (some (bussMountedRulerMoveEntry saved C dst dir heads cells)) (2 * e + C + 5) = _
  exact (congrArg (fun z => bussContinue (F.embedTapes E).toMachine w time
    (some z) (2 * e + C + 5)) hi).symm.trans hr

/-- The mounted movement leaves all cells and all other heads in place. -/
theorem bussMountedRulerMoveExit_tapes {t : ℕ} (saved : Fin (t + 2)) (C : ℕ)
    (dst : Fin (t + 2)) (dir : Move) (heads : Fin (t + 2) → ℕ)
    (cells : Fin (t + 2) → ℕ → Option (Bool ⊕ Fin 1)) (e : ℕ) :
    let z := bussMountedRulerMoveExit saved C dst dir heads cells e
    z.head dst = bussRulerMovePosition dir (e + C) (heads dst) ∧
      (∀ i, i ≠ dst → z.head i = heads i) ∧ z.cells = cells := by
  dsimp only [bussMountedRulerMoveExit]
  exact ⟨Function.update_self _ _ _, fun _ hi => Function.update_of_ne hi _ _, rfl⟩


end

end Agafonov.Closing.Holzer2
