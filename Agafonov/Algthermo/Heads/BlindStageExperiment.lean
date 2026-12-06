module
public import Agafonov.Algthermo.Heads.BlindFiniteExperiment
public import Agafonov.Algthermo.Heads.BlindVirtualJointSupply
public import Agafonov.Algthermo.Heads.BlindStageSpeedLaw
@[expose] public section

/-!
# The independent physical stage experiment

The restricted blind separator (§2.2) samples an independent
virtual target, source corridor and transport stream. The
source-speed, transport, target-speed and raw-count failures
have uniform bounds in the prepared prefix.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo MeasureTheory Multihead
open scoped ENNReal Classical

noncomputable section

/-- The independent target and source streams, followed by
the independent pilot transport stream. -/
abbrev BlindStageStreams := ((ℕ → Fin 2) × (ℕ → Fin 2)) × (ℕ → Fin 2)

/-- Root law of the three streams in a physical stage. -/
def blindStageStreamsLaw : Measure BlindStageStreams :=
  ((fairRootLaw ℕ).prod (fairRootLaw ℕ)).prod (fairRootLaw ℕ)

def fairToggleWord (s : Bool × ℕ) (x : ℕ → Fin 2) (n : ℕ) : Bool × ℕ :=
  (prefixList x n).foldl finiteToggleStep s

/-- The source passes the upper speed check and transport cap,
the virtual target passes the upper speed check, and the raw
retained count is above the required threshold. -/
def blindStageSupplyGood (s : Bool × ℕ) (N : ℕ) (z : BlindStageStreams) : Prop :=
  let u := N/2
  let L := u-5
  let m := L/16
  let sourceEnd := fairToggleWord s z.1.2 u
  5*sourceEnd.2 ≤ 5*s.2+2*u ∧
  N+2 ≤ (fairToggleWord sourceEnd z.2 (4*N)).2 ∧
  5*(fairToggleWord (false,N+2) z.1.1 L).2 ≤ 5*(N+2)+2*L ∧
  (m : ℝ)/8192 ≤ ((blindVirtualRetained z.1.1 z.1.2 m).card : ℝ)

private theorem measurable_fairToggleWord {Ω : Type*} [MeasurableSpace Ω]
    (s : Ω → Bool × ℕ) (x : Ω → ℕ → Fin 2) (hs : Measurable s)
    (hx : ∀ i, Measurable (fun a => x a i)) (n : ℕ) :
    Measurable (fun a => fairToggleWord (s a) (x a) n) := by
  let view (a : Ω) : (Bool × ℕ) × (Fin n → Fin 2) := (s a,fun i => x a i.val)
  have hv : Measurable view := hs.prodMk (Measurable.of_eval (fun i => hx i.val))
  let run (v : (Bool × ℕ) × (Fin n → Fin 2)) := (List.ofFn v.2).foldl finiteToggleStep v.1
  exact (measurable_of_countable run).comp hv

private theorem blindStage_mass_preimage {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ ν)
    (E : Set Y) (hE : MeasurableSet E) : μ (f ⁻¹' E) = ν E := by
  rw [← Measure.map_apply hf.measurable hE,hf.map_eq]

/-- The probability of failing the physical speed and raw-supply
checks is bounded by the sum of their exponential tails. -/
theorem blindStageSupply_failure (s : Bool × ℕ) (N : ℕ) (hN : 100 ≤ N) :
    let u := N/2
    let L := u-5
    let m := L/16
    blindStageStreamsLaw {z | ¬ blindStageSupplyGood s N z} ≤
      ENNReal.ofReal (Real.exp (-(u : ℝ)/1800))+
      ENNReal.ofReal (Real.exp (-(N : ℝ)/128))+
      ENNReal.ofReal (Real.exp (-(L : ℝ)/1800))+
      (ENNReal.ofReal (Real.exp (-((1-Real.log 2)/256)*(m : ℝ)))+
        ENNReal.ofReal (Real.exp (-((1-Real.log 2)/8192)*(m : ℝ)))) := by
  intro u L m
  let μ := fairRootLaw ℕ
  let ν := μ.prod μ
  let source (z : BlindStageStreams) := z.1.2
  let target (z : BlindStageStreams) := z.1.1
  let sourceEnd (p : (ℕ → Fin 2) × (ℕ → Fin 2)) := fairToggleWord s p.2 u
  let A : Set (ℕ → Fin 2) := {x | 5*s.2+2*u < 5*(fairToggleWord s x u).2}
  let B : Set BlindStageStreams := {z | (fairToggleWord (sourceEnd z.1) z.2 (4*N)).2 < N+2}
  let C : Set (ℕ → Fin 2) := {x | 5*(N+2)+2*L < 5*(fairToggleWord (false,N+2) x L).2}
  let D : Set ((ℕ → Fin 2) × (ℕ → Fin 2)) := {p |
    ((blindVirtualRetained p.1 p.2 m).card : ℝ) < (m : ℝ)/8192}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const
      ((measurable_fairToggleWord (fun _ => s) id measurable_const
        (fun i => measurable_pi_apply i) u).snd.const_mul 5))
  have hC : MeasurableSet C :=
    (measurableSet_lt measurable_const
      ((measurable_fairToggleWord (fun _ => (false,N+2)) id measurable_const
        (fun i => measurable_pi_apply i) L).snd.const_mul 5))
  have hD : MeasurableSet D := measurableSet_blindVirtualCount m _
  have hs : Measurable sourceEnd := measurable_fairToggleWord (fun _ => s) Prod.snd measurable_const
    (fun i => (measurable_pi_apply i).comp measurable_snd) u
  have hB : MeasurableSet B := measurableSet_lt
    (measurable_fairToggleWord (sourceEnd ∘ Prod.fst) Prod.snd (hs.comp measurable_fst)
      (fun i => (measurable_pi_apply i).comp measurable_snd) (4*N)).snd measurable_const
  have hfst : MeasurePreserving Prod.fst blindStageStreamsLaw ν := measurePreserving_fst
  have hfsource : MeasurePreserving source blindStageStreamsLaw μ :=
    (measurePreserving_snd (μ := μ) (ν := μ)).comp hfst
  have hftarget : MeasurePreserving target blindStageStreamsLaw μ :=
    (measurePreserving_fst (μ := μ) (ν := μ)).comp hfst
  have hb : blindStageStreamsLaw B ≤ ENNReal.ofReal (Real.exp (-(N : ℝ)/128)) := by
    change (ν.prod μ) B ≤ _
    rw [Measure.prod_apply hB]
    exact (lintegral_mono (fun p => blindFairStage_transport_tail (sourceEnd p) N hN)).trans_eq
      (by rw [lintegral_const,measure_univ,mul_one])
  have hsub : {z | ¬ blindStageSupplyGood s N z} ⊆
      ((source ⁻¹' A ∪ B) ∪ target ⁻¹' C) ∪ Prod.fst ⁻¹' D := by
    intro z hz
    simp only [Set.mem_union,Set.mem_preimage,A,B,C,D,source,target,sourceEnd,Set.mem_ofPred_eq]
    change ¬ (5*(fairToggleWord s z.1.2 u).2 ≤ 5*s.2+2*u ∧
      N+2 ≤ (fairToggleWord (fairToggleWord s z.1.2 u) z.2 (4*N)).2 ∧
      5*(fairToggleWord (false,N+2) z.1.1 L).2 ≤ 5*(N+2)+2*L ∧
      (m : ℝ)/8192 ≤ ((blindVirtualRetained z.1.1 z.1.2 m).card : ℝ)) at hz
    by_contra! hbad
    exact hz ⟨hbad.1.1.1,hbad.1.1.2,hbad.1.2,hbad.2⟩
  calc
    _ ≤ blindStageStreamsLaw (((source ⁻¹' A ∪ B) ∪ target ⁻¹' C) ∪ Prod.fst ⁻¹' D) :=
      measure_mono hsub
    _ ≤ blindStageStreamsLaw (source ⁻¹' A)+blindStageStreamsLaw B+
          blindStageStreamsLaw (target ⁻¹' C)+blindStageStreamsLaw (Prod.fst ⁻¹' D) := by
      exact (measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      rw [blindStage_mass_preimage hfsource A hA,blindStage_mass_preimage hftarget C hC,
        blindStage_mass_preimage hfst D hD]
      exact add_le_add (add_le_add (add_le_add (blindFairStage_upper_tail s u (by dsimp [u]; omega)) hb)
        (blindFairStage_upper_tail (false,N+2) L (by dsimp [L,u]; omega)))
        (blindVirtualRetained_joint_tail m)

/-- A successful independent sample gives exact source and target
geometry on the physical tape and returns to a prepared endpoint
after one closing zero. -/
theorem blindStageSupply_physical (old : ℕ → Fin 2) (z : BlindStageStreams) (N : ℕ)
    (hN : 100 ≤ N) (hprepared : 5*(toggleRun old N).2 ≤ 3*N)
    (hgood : blindStageSupplyGood (toggleRun old N) N z) :
    let source := z.1.2
    let target := z.1.1
    let transport := z.2
    let u := N/2
    let L := u-5
    let m := L/16
    let pilot := blindTransportPilot old source transport N
    let t := blindTransportCut pilot N
    let start := N+u+t
    let x := blindStageVirtualTape old source transport target N
    let y (i : ℕ) := if i = start+L then 0 else x i
    let E := start+L+1
    (∀ i < N, y i = old i) ∧ toggleRun y start = (false,N+2) ∧
      ((toggleRun y E).1 = false ∧ 5*(toggleRun y E).2 ≤ 3*E ∧ 19*N ≤ 10*E ∧ E-N ≤ 13*L) ∧
      (∀ i : Fin m, blindSlotRetained y start i.val ↔ i ∈ blindVirtualRetained target source m) ∧
      (m : ℝ)/8192 ≤ ((blindVirtualRetained target source m).card : ℝ) := by
  intro source target transport u L m pilot t start x y E
  let s := toggleRun old N
  let q := fairToggleWord s source u
  obtain ⟨hsource,hcap,htarget,hraw⟩ := hgood
  have hstartN : N ≤ start := by dsimp [start]; omega
  have hstartU : N+u ≤ start := by dsimp [start]; omega
  have hpilot0 : toggleRun pilot N = s :=
    blindStage_toggle_eq _ _ _ (fun i hi => by simp only [pilot,blindTransportPilot,ite_eq_left hi])
  have hpilotU : toggleRun pilot (N+u) = q := by
    rw [toggleRun_word,hpilot0]
    have H : prefixList (fun i => pilot (N+i)) u = prefixList source u := by
      unfold prefixList
      apply congrArg List.ofFn
      funext i
      have hi := i.isLt
      simp only [pilot,blindTransportPilot,ite_eq_right (by omega : ¬ N+i.val < N),
        ite_eq_left (show N+i.val < N+N/2 by exact Nat.add_lt_add_left hi N),Nat.add_sub_cancel_left]
    rw [H]
    rfl
  have hpilotCap : toggleRun pilot (N+u+4*N) = fairToggleWord q transport (4*N) := by
    rw [toggleRun_word,hpilotU]
    have H : (fun i => pilot (N+u+i)) = transport := by
      funext i
      simp only [pilot,blindTransportPilot,show u = N/2 from rfl,
        ite_eq_right (by omega : ¬ N+N/2+i < N),ite_eq_right (by omega : ¬ N+N/2+i < N+N/2),
        Nat.add_sub_cancel_left]
    rw [H]
    rfl
  have hbefore : (toggleRun pilot (N+u)).2 < N+2 := by
    rw [hpilotU]
    change 5*q.2 ≤ 5*s.2+2*u at hsource
    change 5*s.2 ≤ 3*N at hprepared
    dsimp only [u] at *
    omega
  have hcap' : N+2 ≤ (toggleRun pilot (N+u+4*N)).2 := by rw [hpilotCap]; exact hcap
  obtain ⟨ht,hentrance⟩ := blindStageVirtual_entrance old source transport target N hbefore hcap'
  have hy (i : ℕ) (hi : i < start+L) : y i = x i := by simp only [y,ite_eq_right (ne_of_lt hi)]
  have hbeforeEq (n : ℕ) (hn : n ≤ start) : toggleRun y n = toggleRun pilot n := by
    apply blindStage_toggle_eq
    intro i hi
    rw [hy i (by omega)]
    change (if i < start then pilot i else target (i-start)) = _
    exact ite_eq_left (hi.trans_le hn)
  have hentranceY : toggleRun y start = (false,N+2) := by
    rw [blindStage_toggle_eq y x start (fun i hi => hy i (by omega))]
    exact hentrance
  have hstartEq : toggleRun y (N+u) = q := (hbeforeEq (N+u) hstartU).trans hpilotU
  have hend : toggleRun y (start+L) = fairToggleWord (false,N+2) target L := by
    rw [blindStage_toggle_eq y x _ hy,toggleRun_word,hentrance]
    exact congrArg (fun v => (prefixList v L).foldl finiteToggleStep (false,N+2))
      (funext (blindStageVirtual_streams old source transport target N).2)
  have htailY : 5*(toggleRun y (start+L)).2 ≤ 5*(N+2)+2*L := by rw [hend]; exact htarget
  have hprepY : 5*(toggleRun y N).2 ≤ 3*N := by rw [hbeforeEq N hstartN,hpilot0]; exact hprepared
  have hboundY : 5*(toggleRun y (N+u)).2 ≤ 5*(toggleRun y N).2+2*u := by
    rw [hstartEq,hbeforeEq N hstartN,hpilot0]
    exact hsource
  have hclose : y (start+L) = 0 := by simp only [y,ite_eq_left rfl]
  have hready := blindTransport_closing_zero y N t hN ht hprepY hboundY
    (congrArg Prod.snd hentranceY) htailY hclose
  refine ⟨?_,hentranceY,hready,?_,hraw⟩
  · intro i hi
    rw [hy i (by omega)]
    change (if i < start then pilot i else target (i-start)) = old i
    rw [ite_eq_left (hi.trans_le hstartN)]
    simp only [pilot,blindTransportPilot,ite_eq_left hi]
  · intro i
    have hmL : 16*m ≤ L := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self L 16
    have hm : 16*m+5 ≤ u := by dsimp only [L] at hmL; omega
    have hslotY := (blindVirtualPhysical_slot y N u start m hentranceY hm i).2.2
    have hslotX := (blindVirtualPhysical_slot x N u start m hentrance hm i).2.2
    have hv (j : ℕ) (hj : j < L) : y (start+j) = x (start+j) := hy _ (by omega)
    have hc' := (blindVirtualPhysical_slot x N u start m hentrance hm i).2.1
    have hT : 0+16*i.val+7 < L := by have := i.isLt; omega
    have he : blindVirtualCenter (fun j => y (start+j)) i.val =
        blindVirtualCenter (fun j => x (start+j)) i.val := by
      unfold blindVirtualCenter blindSlotSource
      rw [blindStage_toggle_eq _ _ _ (fun j hj => hv j (hj.trans hT))]
    let c := blindVirtualCenter (fun j => x (start+j)) i.val
    have hc₀ : 2 ≤ c := by unfold c blindVirtualCenter; omega
    have hflank : blindFlankQualified (fun j => y (N+j)) c = true ↔
        blindFlankQualified (fun j => x (N+j)) c = true := by
      rw [blindFlankQualified_iff _ _ hc₀,blindFlankQualified_iff _ _ hc₀]
      change c+2 < u at hc'
      rw [hy (N+(c-2)) (by omega),hy (N+(c-1)) (by omega),
        hy (N+(c+1)) (by omega),hy (N+(c+2)) (by omega)]
    have hguard : blindSlotGuard (fun j => y (start+j)) 0 i.val ↔
        blindSlotGuard (fun j => x (start+j)) 0 i.val := by
      unfold blindSlotGuard
      dsimp only
      have H (j : ℕ) (hj : j ≤ 5) :
          y (start+(0+16*i.val+j)) = x (start+(0+16*i.val+j)) := hv _ (by omega)
      rw [hv (0+16*i.val+6) (by omega)]
      apply and_congr_left
      intro _
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      rw [H j hj]
    rw [hslotY,← (blindStageVirtual_retained old source transport target N m hm hbefore hcap' i),hslotX]
    simp only [blindVirtualRetained,blindVirtualGuards,Finset.mem_filter,Finset.mem_univ,true_and,hguard,he]
    change (blindSlotGuard (fun j => x (start+j)) 0 i.val ∧
      blindFlankQualified (fun j => y (N+j)) c = true) ↔
      (blindSlotGuard (fun j => x (start+j)) 0 i.val ∧
        blindFlankQualified (fun j => x (N+j)) c = true)
    rw [hflank]

private theorem blindFairToggleWord_congr (s : Bool × ℕ) (x y : ℕ → Fin 2) (n : ℕ)
    (h : ∀ i < n, x i = y i) : fairToggleWord s x n = fairToggleWord s y n := by
  unfold fairToggleWord
  congr 1
  unfold prefixList
  congr 1
  funext i
  exact h _ i.isLt

/-- All raw supply tests are determined by the finite stage
vectors, with the source horizon allowed to include padding. -/
theorem blindStageSupply_stable (s : Bool × ℕ) (N H : ℕ) (hH : N/2 ≤ H)
    (z z' : BlindStageStreams)
    (hraw : ∀ i < N/2-5, z.1.1 i = z'.1.1 i)
    (hsource : ∀ i < H, z.1.2 i = z'.1.2 i)
    (ht : ∀ i < 4*N, z.2 i = z'.2 i) :
    blindStageSupplyGood s N z ↔ blindStageSupplyGood s N z' := by
  let m := (N/2-5)/16
  have h₁ := blindFairToggleWord_congr s z.1.2 z'.1.2 (N/2)
    (fun i hi => hsource i (hi.trans_le hH))
  have h₂ := blindFairToggleWord_congr (fairToggleWord s z'.1.2 (N/2)) z.2 z'.2 (4*N) ht
  have h₃ := blindFairToggleWord_congr (false,N+2) z.1.1 z'.1.1 (N/2-5) hraw
  have hm : 16*m ≤ N/2-5 := by unfold m; simpa only [Nat.mul_comm] using Nat.div_mul_le_self (N/2-5) 16
  have hcount : blindVirtualRetained z.1.1 z.1.2 m = blindVirtualRetained z'.1.1 z'.1.2 m := by
    by_cases hU : 5 ≤ N/2
    · exact blindVirtualRetained_stable z.1.1 z'.1.1 z.1.2 z'.1.2 m
        (fun i hi => hraw i (hi.trans_le hm)) (fun i hi => hsource i (by omega))
    · have hm₀ : m = 0 := by unfold m; omega
      rw [hm₀]
      ext i
      exact Fin.elim0 i
  unfold blindStageSupplyGood
  dsimp only
  rw [h₁,h₂,h₃,hcount]

/-- A finite stage sample contains the primitive target vector,
the padded source corridor and the capped transport word. -/
abbrev BlindFiniteStageSample (H N d : ℕ) :=
  ((Fin (N/2-5) → Fin (2*d)) × (Fin H → Fin 2)) × (Fin (4*N) → Fin 2)

/-- The raw target word, source and transport of a finite sample. -/
def blindFiniteStageStreams {H N d : ℕ} (b : ℕ)
    (z : BlindFiniteStageSample H N d) : BlindStageStreams :=
  ((finiteEmissionDraws (fun i => (blindUniformDraw b (z.1.1 i)).2),
    finiteEmissionDraws z.1.2),finiteEmissionDraws z.2)

/-- The same speed and slot-supply failure bound holds on the
joint finite primitive experiment. -/
theorem blindStageSupply_finite_failure (s : Bool × ℕ) (N H d b : ℕ)
    (hN : 100 ≤ N) (hH : N/2 ≤ H) (hd : 0 < d) :
    letI : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
    let u := N/2
    let L := u-5
    let m := L/16
    finiteUniformLaw (BlindFiniteStageSample H N d) {z | ¬ blindStageSupplyGood s N (blindFiniteStageStreams b z)} ≤
      ENNReal.ofReal (Real.exp (-(u : ℝ)/1800))+
      ENNReal.ofReal (Real.exp (-(N : ℝ)/128))+
      ENNReal.ofReal (Real.exp (-(L : ℝ)/1800))+
      (ENNReal.ofReal (Real.exp (-((1-Real.log 2)/256)*(m : ℝ)))+
        ENNReal.ofReal (Real.exp (-((1-Real.log 2)/8192)*(m : ℝ)))) := by
  let : Nonempty (Fin (2*d)) := ⟨⟨0,by omega⟩⟩
  intro u L m
  let F := ((Fin L → Fin 2) × (Fin H → Fin 2)) × (Fin (4*N) → Fin 2)
  let f (z : BlindStageStreams) : F := ((fun i => z.1.1 i.val,fun i => z.1.2 i.val),fun i => z.2 i.val)
  let pad (v : F) : BlindStageStreams := ((finiteEmissionDraws v.1.1,finiteEmissionDraws v.1.2),finiteEmissionDraws v.2)
  let E : Set F := {v | ¬ blindStageSupplyGood s N (pad v)}
  have hread (n : ℕ) : MeasurePreserving (fun (z : ℕ → Fin 2) (i : Fin n) => z i.val)
      (fairRootLaw ℕ) (finiteUniformLaw (Fin n → Fin 2)) :=
    ⟨Measurable.of_eval (fun i => measurable_pi_apply i.val),fairRoot_map_initialVector n⟩
  have hp₁ := uniformProduct_projection (fairRootLaw ℕ) (fairRootLaw ℕ) _ _ (hread L) (hread H)
  have hp : MeasurePreserving f blindStageStreamsLaw (finiteUniformLaw F) :=
    uniformProduct_projection _ _ _ _ hp₁ (hread (4*N))
  have he : {z : BlindStageStreams | ¬ blindStageSupplyGood s N z} = f ⁻¹' E := by
    ext z
    apply not_congr
    apply blindStageSupply_stable s N H hH
    · intro i hi
      simp only [pad,f,finiteEmissionDraws,dite_eq_left (show i < L from hi)]
    · intro i hi
      simp only [pad,f,finiteEmissionDraws,dite_eq_left hi]
    · intro i hi
      simp only [pad,f,finiteEmissionDraws,dite_eq_left hi]
  have hmass := blindStageSupply_failure s N hN
  rw [he,← Measure.map_apply hp.measurable (Set.toFinite E).measurableSet,hp.map_eq] at hmass
  let g (z : BlindFiniteStageSample H N d) : F :=
    ((fun i => (blindUniformDraw b (z.1.1 i)).2,z.1.2),z.2)
  have hg₁ := uniformProduct_projection (finiteUniformLaw (Fin L → Fin (2*d)))
    (finiteUniformLaw (Fin H → Fin 2)) _ id (blindUniformDraw_raw_preserving d b L hd)
    (MeasurePreserving.id _)
  rw [finiteUniform_prod_eq] at hg₁
  have hg := uniformProduct_projection
    (finiteUniformLaw ((Fin L → Fin (2*d)) × (Fin H → Fin 2)))
    (finiteUniformLaw (Fin (4*N) → Fin 2)) _ id hg₁ (MeasurePreserving.id _)
  rw [finiteUniform_prod_eq] at hg
  have hg' : MeasurePreserving g (finiteUniformLaw (BlindFiniteStageSample H N d)) (finiteUniformLaw F) := hg
  change finiteUniformLaw (BlindFiniteStageSample H N d) (g ⁻¹' E) ≤ _
  rw [← Measure.map_apply hg'.measurable (Set.toFinite E).measurableSet,hg'.map_eq]
  exact hmass

end
end Agafonov.Algthermo.Heads
