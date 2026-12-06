module
public import Agafonov.Algthermo.Heads.BlindVirtualSupply
public import Agafonov.Algthermo.Heads.BlindTargetNeutrality
@[expose] public section

/-!
# Virtual and physical guarded slots

When the transport in the restricted blind separator (§2.2) stops
at the first admissible idle state, the target continuation determines
all source addresses in local coordinates. Four-flank qualification
is then entirely inside the source corridor and is preserved by the
permitted target writes.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo
open scoped Classical

/-- At every complete target slot the virtual source address and both
flanks are inside the corridor. The physical retention criterion is
exactly the virtual guard and the flank test in the source corridor. -/
theorem blindVirtualPhysical_slot (x : ℕ → Fin 2) (N u start m : ℕ)
    (hstart : toggleRun x start = (false,N+2))
    (hlen : 16*m+5 ≤ u) (i : Fin m) :
    let v := fun j => x (start+j)
    let source := fun j => x (N+j)
    let c := blindVirtualCenter v i.val
    blindSlotSource x start i.val = N+c ∧ c+2 < u ∧
      (blindSlotRetained x start i.val ↔ i ∈ blindVirtualRetained v source m) := by
  intro v source c
  let t := 16*i.val+7
  have hu : 5 ≤ u := by omega
  have ht : t ≤ u-5 := by dsimp [t]; have := i.isLt; omega
  have hpos : (toggleRun x start).2 = N+2 := congrArg Prod.snd hstart
  have hsrc : blindSlotSource x start i.val = N+c := by
    have H := congrArg Prod.snd (toggleRun_shift_phase_zero x start (N+2) hstart t)
    simpa only [blindSlotSource,c,blindVirtualCenter,Nat.zero_add,t,Nat.add_assoc] using H
  have hbound := blindTransport_corridor x N u start hu hpos t ht
  have hcu : c+2 < u := by
    have he := hbound.2
    change blindSlotSource x start i.val+2 < N+u at he
    rw [hsrc] at he
    omega
  have hc : 2 ≤ c := by dsimp [c,blindVirtualCenter]; omega
  have hguard : blindSlotGuard x start i.val ↔ blindSlotGuard v 0 i.val := by
    simp only [blindSlotGuard,v,Nat.zero_add,Nat.add_assoc]
  refine ⟨hsrc,hcu,?_⟩
  unfold blindSlotRetained blindVirtualRetained
  rw [Finset.mem_filter,blindFlankQualified_iff source c hc]
  simp only [blindVirtualGuards,Finset.mem_filter,Finset.mem_univ,true_and,← hguard]
  rw [hsrc]
  dsimp only [source]
  rw [show N+c-2=N+(c-2) by omega,show N+c-1=N+(c-1) by omega,← Nat.add_assoc,← Nat.add_assoc]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by omega,h.2⟩⟩

/-- A physical slot retains its virtual source if the only subsequent
target changes are at the guarded centers. -/
theorem blindVirtualPhysical_overwrite (x y : ℕ → Fin 2) (N u start m : ℕ)
    (hstart : toggleRun x start = (false,N+2)) (hlen : 16*m+5 ≤ u)
    (hwrite : N+u ≤ start)
    (hchange : ∀ n, (¬ ∃ i<m, blindSlotGuard x start i ∧ n = start+16*i+7) → x n = y n) :
    (∀ n, toggleRun x n = toggleRun y n) ∧
    ∀ i : Fin m, blindSlotRetained y start i.val ↔
      i ∈ blindVirtualRetained (fun j => x (start+j)) (fun j => x (N+j)) m := by
  have hold (i : ℕ) (hi : i < m) (_ : blindSlotGuard x start i) : blindSlotSource x start i+2 < start := by
    obtain ⟨hs,hc,_⟩ := blindVirtualPhysical_slot x N u start m hstart hlen ⟨i,hi⟩
    dsimp only at hs hc
    rw [hs]
    omega
  obtain ⟨hr,_,hret⟩ := blindTarget_overwrite_neutral x y start m hold hchange
  exact ⟨hr,fun i => (hret i.val i.isLt).symm.trans
    (blindVirtualPhysical_slot x N u start m hstart hlen i).2.2⟩

end Agafonov.Algthermo.Heads
