module
public import Agafonov.Algthermo.Heads.SelectorPairedHistory
@[expose] public section

/-!
# Separate stream offsets at a synchronized physical clock restart

The paired rank increments in *Selection-based multi-head
Kamae–Weiss* (§3.14.10–12) restart just before the next shared
letter. The shared rank shifts equally on both sides while
private discarded, corridor and dummy counters shift separately.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- The paired root map at a synchronized cut. The retained
pair offset is common and each side has its own three private
physical counters. -/
def selectorPairedOffset (B : ℕ) (offset : Bool → ℕ × ℕ × ℕ) :
    SelectorPairedRoots → SelectorPairedRoots
  | .inl i => .inl (i+B)
  | .inr (p,r) => .inr (p,selectorFreeRootOffset B (offset p).1 (offset p).2.1 (offset p).2.2 r)

/-- The joint offset restricts to each side's ordinary root shift. -/
theorem selectorPairedOffset_side (B : ℕ) (offset : Bool → ℕ × ℕ × ℕ) (p : Bool) (a : SelectorFreeRoots) :
    selectorPairedOffset B offset (selectorPairedRoot p a) =
      selectorPairedRoot p (selectorFreeRootOffset B (offset p).1 (offset p).2.1 (offset p).2.2 a) := by
  rcases a with ((⟨r,i⟩|a)|(a|a))
  · by_cases h : r = p.toNat <;> simp [selectorPairedRoot,selectorPairedOffset,selectorFreeRootOffset,h]
  · rfl
  · rfl
  · rfl

private theorem selectorFreeRootOffset_injective (B d p t : ℕ) :
    Function.Injective (selectorFreeRootOffset B d p t) := by
  rintro ((⟨r,i⟩|a)|(a|a)) ((⟨r',i'⟩|b)|(b|b)) h <;>
    simp only [selectorFreeRootOffset,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
      Prod.mk.injEq] at h ⊢ <;> omega

/-- Shifting forward through the independent streams preserves
all distinctions between their root coordinates. -/
theorem selectorPairedOffset_injective (B : ℕ) (offset : Bool → ℕ × ℕ × ℕ) :
    Function.Injective (selectorPairedOffset B offset) := by
  rintro (a|⟨p,a⟩) (b|⟨r,b⟩) h
  · exact congrArg Sum.inl (Nat.add_right_cancel (Sum.inl.inj h))
  · contradiction
  · contradiction
  · have he := Sum.inr.inj h
    have hp : p = r := congrArg Prod.fst he
    subst r
    have hroots := congrArg Prod.snd he
    exact congrArg Sum.inr (congrArg (fun a => (p,a))
      (selectorFreeRootOffset_injective B (offset p).1 (offset p).2.1 (offset p).2.2 hroots))

/-- The counters of the two histories prescribe an exact joint
root offset at their common-rank cut. -/
def selectorPairedHistoryOffset {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s t : Fin q × Fin 2) (u v : List (Fin 2 × Fin 2)) (p : Bool) : ℕ × ℕ × ℕ :=
  let w := if p then v else u
  let z := selectorFreeReadState R (if p then t else s) p w
  (z.discarded,z.moved,w.length)

private theorem selectorPairedWord_snoc {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (x : SelectorPairedRoots → Fin 2) (n : ℕ) :
    let w := selectorPairedWord R s p x n
    let a := x (selectorPairedRoot p (selectorFreeLeaderRoot R s p w))
    selectorPairedWord R s p x (n+1) =
      w++[(a,x (selectorPairedRoot p (selectorFreeTrailerRoot R s p w a)))] := rfl

/-- Continuing one realized history after its synchronized rank
cut agrees with a restarted free world on the shifted root array. -/
theorem selectorPairedWord_restart {q : ℕ} (R : SelectionRule 2 1 (Fin q))
    (s : Fin q × Fin 2) (p : Bool) (x : SelectorPairedRoots → Fin 2)
    (u : List (Fin 2 × Fin 2)) (B n : ℕ) (hu : selectorPairedWord R s p x u.length = u)
    (hkept : (selectorFreeReadState R s p u).kept = p.toNat+2*B)
    (offset : Bool → ℕ × ℕ × ℕ)
    (hoffset : offset p = ((selectorFreeReadState R s p u).discarded,
      (selectorFreeReadState R s p u).moved,u.length)) :
    selectorPairedWord R s p x (u.length+n) =
      u++selectorPairedWord R (selectorFreeReadState R s p u).vertex p
        (x ∘ selectorPairedOffset B offset) n := by
  let z := selectorFreeReadState R s p u
  let y := x ∘ selectorPairedOffset B offset
  induction n with
  | zero =>
      change selectorPairedWord R s p x u.length = u++[]
      simpa only [List.append_nil] using hu
  | succ n ih =>
      let v := selectorPairedWord R z.vertex p y n
      have hL : selectorPairedRoot p (selectorFreeLeaderRoot R s p (u++v)) =
          selectorPairedOffset B offset (selectorPairedRoot p (selectorFreeLeaderRoot R z.vertex p v)) := by
        rw [selectorFreeLeaderRoot_restart R s p u v B hkept,selectorPairedOffset_side,hoffset]
      have hT (a : Fin 2) : selectorPairedRoot p (selectorFreeTrailerRoot R s p (u++v) a) =
          selectorPairedOffset B offset (selectorPairedRoot p (selectorFreeTrailerRoot R z.vertex p v a)) := by
        rw [selectorFreeTrailerRoot_restart R s p u v B hkept,selectorPairedOffset_side,hoffset]
      rw [Nat.add_succ,selectorPairedWord_snoc,ih,selectorPairedWord_snoc]
      change (u++v)++[(x (selectorPairedRoot p (selectorFreeLeaderRoot R s p (u++v))),
        x (selectorPairedRoot p (selectorFreeTrailerRoot R s p (u++v)
          (x (selectorPairedRoot p (selectorFreeLeaderRoot R s p (u++v)))))))] =
        u++(v++[(y (selectorPairedRoot p (selectorFreeLeaderRoot R z.vertex p v)),
          y (selectorPairedRoot p (selectorFreeTrailerRoot R z.vertex p v
            (y (selectorPairedRoot p (selectorFreeLeaderRoot R z.vertex p v))))))])
      rw [hL,hT,List.append_assoc]
      rfl

end Agafonov.Algthermo.Heads
