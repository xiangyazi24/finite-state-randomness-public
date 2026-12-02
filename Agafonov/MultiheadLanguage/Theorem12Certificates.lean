import Agafonov.MultiheadLanguage.Theorem12CertificateArithmetic
import Agafonov.MultiheadLanguage.Theorem12Horizon
import Agafonov.MultiheadLanguage.Theorem12Guards
import Mathlib.Data.Fintype.Pi

/-!
# Finite guarded affine certificates for padded trajectories

Ďuriš, Královič and Pardubská, JCSS 114 (2020), Theorem 12,
repaired Lemma 15 and errata E8, E9, E11.

The finite alternatives are a transient endpoint, a periodic horizon
endpoint, or a periodic right-marker hit. The last source time, not
merely the endpoint, must have the frozen marker vector.
-/

namespace Agafonov.MultiheadLanguage.TwelveCertificate

variable {α : Type} {h q : ℕ}

noncomputable section

abbrev trace (A : Machine α h q) (a : α) (n t : ℕ) : Config h q :=
  twelvePaddedTrace A (List.replicate n a) t

def TraceAt (A : Machine α h q) (a : α) (n S : ℕ)
    (s : Fin q) (P : Fin h → ℕ) : Prop :=
  (trace A a n S).state = s ∧ ∀ i, (trace A a n S).pos i + 1 = P i

def StatusAt (A : Machine α h q) (a : α) (n t : ℕ)
    (right : Fin h → Bool) : Prop :=
  ∀ i, (trace A a n t).pos i = n ↔ right i = true

private theorem trace_bound (A : Machine α h q) (a : α) (n t : ℕ) (i : Fin h) :
    (trace A a n t).pos i ≤ n := by
  simpa only [List.length_replicate] using
    twelvePaddedTrace_pos_le A (List.replicate n a) t i

private theorem frozen_view (a : α) (n : ℕ) (c : Config h q)
    (right : Fin h → Bool) (hb : ∀ i, c.pos i ≤ n)
    (hr : ∀ i, c.pos i = n ↔ right i = true) :
    observe false (List.replicate n a) c = TwelveFrozenView a right := by
  have he : (fun i => (List.replicate n a)[c.pos i]?) =
      (fun i => if right i then none else some a) := by
    funext i
    rw [List.getElem?_replicate]
    by_cases hi : right i = true
    · have hn := (hr i).mpr hi
      simp [hi, hn]
    · have hn : c.pos i < n := by
        have hne : c.pos i ≠ n := fun e => hi ((hr i).mp e)
        have hl := hb i
        omega
      simp [hi, hn]
  change View.mk _ (fun _ _ => false) = View.mk _ (fun _ _ => false)
  rw [he]

private theorem enabled_from_step (A : Machine α h q) (a : α)
    (n : ℕ) (right : Fin h → Bool) (c d : Config h q)
    (hv : observe false (List.replicate n a) c = TwelveFrozenView a right)
    (hr : ∀ i, c.pos i = n ↔ right i = true)
    (hs : Step false A (List.replicate n a) c d) :
    ∃ z, TwelveFrozenEnabled A a right c.state z ∧
      d.state = z.1 ∧ ∀ i, d.pos i = c.pos i + (z.2 i).toNat := by
  obtain ⟨hh, z, hz, hstate, hpos, hb⟩ := hs
  rw [hv] at hz
  refine ⟨z, ⟨hh, hz, ?_⟩, hstate, hpos⟩
  intro i hi
  have hn := (hr i).mpr hi
  have hle := hb i
  rw [List.length_replicate, hpos i, hn] at hle
  cases hm : z.2 i
  · rfl
  · simp [hm] at hle

private theorem step_from_enabled (A : Machine α h q) (a : α)
    (n : ℕ) (right : Fin h → Bool) (c : Config h q)
    (hv : observe false (List.replicate n a) c = TwelveFrozenView a right)
    (hb : ∀ i, c.pos i ≤ n)
    (hr : ∀ i, c.pos i = n ↔ right i = true)
    (z : Action q h) (hz : TwelveFrozenEnabled A a right c.state z) :
    Step false A (List.replicate n a) c
      ⟨z.1, fun i => c.pos i + (z.2 i).toNat⟩ := by
  refine ⟨hz.1, z, ?_, rfl, fun _ => rfl, ?_⟩
  · rw [hv]
    exact hz.2.1
  · intro i
    change c.pos i + (z.2 i).toNat ≤ (List.replicate n a).length
    rw [List.length_replicate]
    by_cases hi : right i = true
    · rw [hz.2.2 i hi]
      exact hb i
    · have hlt : c.pos i < n := by
        have hne : c.pos i ≠ n := fun e => hi ((hr i).mp e)
        have hl := hb i
        omega
      have hm := Bool.toNat_le (z.2 i)
      omega

/-- In a constant-marker phase the deterministic padded source
uses the autonomous table, including the no-step padding case. -/
theorem frozen_trace_step (A : Machine α h q) (hA : Deterministic A)
    (a : α) (n t : ℕ) (right : Fin h → Bool)
    (F : Fin q → Action q h) (hF : TwelveFrozenTable A a right F)
    (hr : StatusAt A a n t right) :
    (trace A a n (t + 1)).state = (F (trace A a n t).state).1 ∧
      ∀ i, (trace A a n (t + 1)).pos i =
        (trace A a n t).pos i + ((F (trace A a n t).state).2 i).toNat := by
  let c := trace A a n t
  let d := trace A a n (t + 1)
  have hb : ∀ i, c.pos i ≤ n := trace_bound A a n t
  have hv := frozen_view a n c right hb hr
  have hstep : Step false A (List.replicate n a) c d ∨
      (d = c ∧ ∀ e, ¬ Step false A (List.replicate n a) c e) :=
    twelvePaddedTrace_succ_cases A (List.replicate n a) t
  change d.state = (F c.state).1 ∧
    ∀ i, d.pos i = c.pos i + ((F c.state).2 i).toNat
  rcases hF c.state with he | ⟨hno, hpad⟩
  · rcases hstep with hs | ⟨_, hd⟩
    · obtain ⟨z, hz, hstate, hpos⟩ := enabled_from_step A a n right c d hv hr hs
      have hh := hA c.state (TwelveFrozenView a right) z (F c.state) hz.2.1 he.2.1
      subst z
      exact ⟨hstate, hpos⟩
    · exact (hd _ (step_from_enabled A a n right c hv hb hr _ he)).elim
  · rcases hstep with hs | ⟨hd, _⟩
    · obtain ⟨z, hz, _, _⟩ := enabled_from_step A a n right c d hv hr hs
      exact (hno z hz).elim
    · rw [hd, hpad]
      simp

/-- Replay can be justified either by actual source statuses, or
by predicted statuses established from affine boundary guards. -/
theorem trace_orbit (A : Machine α h q) (hA : Deterministic A)
    (a : α) (n S L : ℕ) (right : Fin h → Bool)
    (F : Fin q → Action q h) (hF : TwelveFrozenTable A a right F)
    (s : Fin q) (P : Fin h → ℕ) (hs : TraceAt A a n S s P)
    (hstatus : ∀ t < L,
      TraceAt A a n (S + t) (twelveOrbitState F s t)
        (fun i => P i + twelveOrbitDisplacement F s t i) →
      StatusAt A a n (S + t) right) :
    ∀ t ≤ L, TraceAt A a n (S + t) (twelveOrbitState F s t)
      (fun i => P i + twelveOrbitDisplacement F s t i) := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa only [Nat.add_zero, twelveOrbitState, twelveOrbitDisplacement] using hs
  | succ t ih =>
    intro ht
    have ht' : t < L := by omega
    have hm := ih (Nat.le_of_lt ht')
    have hh := frozen_trace_step A hA a n (S + t) right F hF
      (hstatus t ht' hm)
    change (trace A a n (S + (t + 1))).state =
        (F (twelveOrbitState F s t)).1 ∧
      ∀ i, (trace A a n (S + (t + 1))).pos i + 1 =
        P i + (twelveOrbitDisplacement F s t i +
          ((F (twelveOrbitState F s t)).2 i).toNat)
    rw [← Nat.add_assoc, hh.1, hm.1]
    refine ⟨rfl, ?_⟩
    intro i
    rw [hh.2 i, hm.1]
    have hi := hm.2 i
    change (trace A a n (S + t)).pos i + 1 =
      P i + twelveOrbitDisplacement F s t i at hi
    omega

def horizonQuotient (S : TwelveAffine) (u p : ℕ) (hp : 0 < p)
    (r : Fin p) (q h : ℕ) : TwelveAffine :=
  divide (minus (minus (horizon q h) S) (constant ((u + r.val + 1 : ℕ) : ℤ))) p hp

def eventQuotient (P : Fin h → TwelveAffine) (F : Fin q → Action q h)
    (s : Fin q) (u p : ℕ) (r : Fin p) (i : Fin h) : TwelveAffine :=
  divide (minus (minus marker (P i))
    (constant (twelveOrbitDisplacement F s (u + r.val + 1) i : ℤ)))
    (max 1 (velocity F s u p i)) (by omega)

/-- Only finitely many timings are enumerated. A zero-velocity head
may produce a redundant candidate; it is never needed for coverage,
and the actual marker-status guard still checks its soundness. -/
def timings (S : TwelveAffine) (P : Fin h → TwelveAffine)
    (F : Fin q → Action q h) (s : Fin q) (u p : ℕ)
    (hop : TwelveOrbitPeriodic F s u p) : List (Timing F s u p) :=
  ((Finset.univ : Finset (Fin u)).toList.map (shortTiming F s u p)) ++
    ((Finset.univ : Finset (Fin p)).toList.flatMap fun r =>
      longTiming F s u p hop r (horizonQuotient S u p hop.1 r q h) ::
        (Finset.univ : Finset (Fin h)).toList.map (fun i =>
          longTiming F s u p hop r (eventQuotient P F s u p r i)))

private theorem periodic_duration_value (F : Fin q → Action q h) (s : Fin q)
    (u p : ℕ) (hop : TwelveOrbitPeriodic F s u p) (r : Fin p)
    (Z : TwelveAffine) (n z L : ℕ) (hz : Z.exactAt n z)
    (hL : L = u + p * z + r.val + 1) :
    (longTiming F s u p hop r Z).duration.value n = L := by
  have he := plus_nat_exact (constant_nat_exact n (u + r.val + 1))
    (scale_nat_exact p hz)
  have hidx : u + r.val + 1 + p * z = L := by omega
  rw [hidx] at he
  exact value_of_exact he

/-- Completeness of the finite timing alternatives. The marker-hit
premise refers to the last SOURCE time and guarantees positive velocity. -/
theorem timings_cover (S : TwelveAffine) (P : Fin h → TwelveAffine)
    (F : Fin q → Action q h) (s : Fin q) (u p : ℕ)
    (hop : TwelveOrbitPeriodic F s u p) (n L : ℕ)
    (hS : S.exactAt n (S.value n))
    (hP : ∀ i, (P i).exactAt n ((P i).value n))
    (hL : 0 < L) (hbound : S.value n + L ≤ TwelveHorizon q h n)
    (hevent : S.value n + L < TwelveHorizon q h n →
      ∃ i, (P i).value n + twelveOrbitDisplacement F s (L - 1) i < n + 1 ∧
        (P i).value n + twelveOrbitDisplacement F s L i = n + 1) :
    ∃ T ∈ timings S P F s u p hop, T.duration.value n = L ∧ T.guard.holds n := by
  classical
  by_cases hshort : L ≤ u
  · let d : Fin u := ⟨L - 1, by omega⟩
    refine ⟨shortTiming F s u p d, ?_, ?_, ?_⟩
    · unfold timings
      exact List.mem_append.mpr (Or.inl
        (List.mem_map.mpr ⟨d, by simp, rfl⟩))
    · have he := constant_nat_exact n (d.val + 1)
      have hd : d.val + 1 = L := by dsimp [d]; omega
      change (constant ((d.val + 1 : ℕ) : ℤ)).value n = L
      exact (value_of_exact he).trans hd
    · change 0 ≤ (0 : ℤ) * (n : ℤ) + 0
      simp
  · let z := (L - 1 - u) / p
    let r : Fin p := ⟨(L - 1 - u) % p, Nat.mod_lt _ hop.1⟩
    have hdecomp : L = u + p * z + r.val + 1 := by
      have hd := Nat.mod_add_div (L - 1 - u) p
      change r.val + p * z = L - 1 - u at hd
      omega
    by_cases hH : S.value n + L = TwelveHorizon q h n
    · let Z := horizonQuotient S u p hop.1 r q h
      have hnat : TwelveHorizon q h n = S.value n + (u + r.val + 1) + p * z := by omega
      have hint : (TwelveHorizon q h n : ℤ) = (S.value n : ℤ) +
          ((u + r.val + 1 : ℕ) : ℤ) + (p : ℤ) * (z : ℤ) := by
        exact_mod_cast hnat
      have hn : Exact (minus (minus (horizon q h) S)
          (constant ((u + r.val + 1 : ℕ) : ℤ))) n ((p : ℤ) * (z : ℤ)) := by
        have hh := minus_exact
          (minus_exact (show Exact (horizon q h) n (TwelveHorizon q h n : ℤ)
            from horizon_exact q h n) (show Exact S n (S.value n : ℤ) from hS))
          (constant_exact n ((u + r.val + 1 : ℕ) : ℤ))
        have he : (TwelveHorizon q h n : ℤ) - (S.value n : ℤ) -
            ((u + r.val + 1 : ℕ) : ℤ) = (p : ℤ) * (z : ℤ) := by linarith
        rw [he] at hh
        exact hh
      have hz : Z.exactAt n z := divide_exact hop.1 hn
      refine ⟨longTiming F s u p hop r Z, ?_, ?_, integral_of_exact hz⟩
      · unfold timings
        apply List.mem_append.mpr
        right
        exact List.mem_flatMap.mpr ⟨r, by simp, List.mem_cons.mpr (Or.inl rfl)⟩
      · exact periodic_duration_value F s u p hop r Z n z L hz hdecomp
    · obtain ⟨i, hi, hend⟩ := hevent (lt_of_le_of_ne hbound hH)
      have hidx : L - 1 = u + p * z + r.val := by omega
      have hmove : twelveOrbitDisplacement F s (L - 1) i <
          twelveOrbitDisplacement F s L i := by omega
      have hv : 0 < velocity F s u p i := by
        rw [hidx, hdecomp] at hmove
        exact velocity_pos_of_move F s u p z r.val hop r.isLt i hmove
      have hmax : max 1 (velocity F s u p i) = velocity F s u p i :=
        max_eq_right (by omega)
      have hdisp := (orbit_period_succ F s u p z r.val hop r.isLt).2 i
      rw [hdecomp, hdisp] at hend
      have hnat : n + 1 = (P i).value n +
          twelveOrbitDisplacement F s (u + r.val + 1) i +
          max 1 (velocity F s u p i) * z := by
        rw [hmax, Nat.mul_comm (velocity F s u p i) z]
        change n + 1 = (P i).value n +
          twelveOrbitDisplacement F s (u + r.val + 1) i +
          z * (twelveOrbitDisplacement F s (u + p) i -
            twelveOrbitDisplacement F s u i)
        omega
      have hint : ((n + 1 : ℕ) : ℤ) = ((P i).value n : ℤ) +
          (twelveOrbitDisplacement F s (u + r.val + 1) i : ℤ) +
          ((max 1 (velocity F s u p i) : ℕ) : ℤ) * (z : ℤ) := by exact_mod_cast hnat
      let Z := eventQuotient P F s u p r i
      have hn : Exact (minus (minus marker (P i))
          (constant (twelveOrbitDisplacement F s (u + r.val + 1) i : ℤ))) n
          (((max 1 (velocity F s u p i) : ℕ) : ℤ) * (z : ℤ)) := by
        have hh := minus_exact
          (minus_exact (show Exact marker n ((n + 1 : ℕ) : ℤ) from marker_exact n)
            (show Exact (P i) n ((P i).value n : ℤ) from hP i))
          (constant_exact n (twelveOrbitDisplacement F s (u + r.val + 1) i : ℤ))
        have he : ((n + 1 : ℕ) : ℤ) - ((P i).value n : ℤ) -
            (twelveOrbitDisplacement F s (u + r.val + 1) i : ℤ) =
            ((max 1 (velocity F s u p i) : ℕ) : ℤ) * (z : ℤ) := by linarith
        rw [he] at hh
        exact hh
      have hz : Z.exactAt n z :=
        divide_exact (d := max 1 (velocity F s u p i)) (by omega) hn
      refine ⟨longTiming F s u p hop r Z, ?_, ?_, integral_of_exact hz⟩
      · unfold timings
        apply List.mem_append.mpr
        right
        apply List.mem_flatMap.mpr
        exact ⟨r, by simp, List.mem_cons.mpr (Or.inr
          (List.mem_map.mpr ⟨i, by simp, rfl⟩))⟩
      · exact periodic_duration_value F s u p hop r Z n z L hz hdecomp

/-- A piece packages the autonomous orbit and one affine timing
alternative. Its source state is a parameter, not length data. -/
structure Piece (A : Machine α h q) (a : α) (s : Fin q) where
  right : Fin h → Bool
  table : Fin q → Action q h
  transient : ℕ
  period : ℕ
  frozen : TwelveFrozenTable A a right table
  periodic : TwelveOrbitPeriodic table s transient period
  timing : Timing table s transient period

def Piece.code {A : Machine α h q} {a : α} {s : Fin q}
    (B : Piece A a s) (S : TwelveAffine) (P : Fin h → TwelveAffine) :
    TwelvePhaseCode h q where
  start := S
  duration := B.timing.duration
  origin := P
  ending i := plus (P i) (B.timing.ending i)
  right := B.right
  state := s
  table := B.table
  transient := B.transient
  period := B.period
  residue := B.timing.residue
  quotient := B.timing.quotient

def Piece.preceding {A : Machine α h q} {a : α} {s : Fin q}
    (B : Piece A a s) (P : Fin h → TwelveAffine) (i : Fin h) : TwelveAffine :=
  plus (P i) (B.timing.preceding i)

def Piece.endTime {A : Machine α h q} {a : α} {s : Fin q}
    (B : Piece A a s) (S : TwelveAffine) : TwelveAffine :=
  plus S B.timing.duration

def Piece.guard {A : Machine α h q} {a : α} {s : Fin q}
    (B : Piece A a s) (S : TwelveAffine) (P : Fin h → TwelveAffine) : TwelveGuard :=
  .both B.timing.guard
    (.both (leGuard (B.endTime S) (horizon q h))
      (.both (statusVector B.right P)
        (.both (statusVector B.right (B.preceding P))
          (.either (eqGuard (B.endTime S) (horizon q h))
            (.neg (statusVector B.right (B.code S P).ending))))))

private theorem statusVector_bound {n : ℕ} (right : Fin h → Bool)
    (P : Fin h → TwelveAffine) (m : Fin h → ℕ)
    (he : ∀ i, (P i).exactAt n (m i))
    (hg : (statusVector right P).holds n) :
    ∀ i, m i ≤ n + 1 := by
  intro i
  have hi := (guardList_iff _ n).mp hg
    (statusGuard (right i) (P i)) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  cases hr : right i
  · rw [hr] at hi
    change (leGuard (P i) lengthExpr).holds n at hi
    exact ((leGuard_iff (he i) (length_exact n)).mp hi).trans (Nat.le_succ n)
  · rw [hr] at hi
    change (eqGuard (P i) marker).holds n at hi
    exact ((eqGuard_iff (he i) (marker_exact n)).mp hi).le

private theorem trace_status_iff {A : Machine α h q} {a : α} {n t : ℕ}
    {s : Fin q} {m : Fin h → ℕ} (ht : TraceAt A a n t s m)
    (right : Fin h → Bool) :
    StatusAt A a n t right ↔ ∀ i, (m i = n + 1 ↔ right i = true) := by
  have he (i : Fin h) : (trace A a n t).pos i = n ↔ m i = n + 1 := by
    have hi := ht.2 i
    omega
  exact ⟨fun H i => (he i).symm.trans (H i),
    fun H i => (he i).trans (H i)⟩

private theorem trace_physical_bound {A : Machine α h q} {a : α} {n t : ℕ}
    {s : Fin q} {m : Fin h → ℕ} (ht : TraceAt A a n t s m) :
    ∀ i, m i ≤ n + 1 := by
  intro i
  have hi := trace_bound A a n t i
  have he := ht.2 i
  omega

/-- The endpoint guards imply the same marker vector at every
source time of the phase. Thus a guessed early marker hit is rejected. -/
theorem piece_sound {A : Machine α h q} {a : α} {s : Fin q}
    (hA : Deterministic A) (B : Piece A a s)
    (S : TwelveAffine) (P : Fin h → TwelveAffine) (n : ℕ)
    (hS : S.exactAt n (S.value n))
    (hP : ∀ i, (P i).exactAt n ((P i).value n))
    (hs : TraceAt A a n (S.value n) s (fun i => (P i).value n))
    (hg : (B.guard S P).holds n) :
    let C := B.code S P
    let L := C.duration.value n
    0 < L ∧ S.value n + L ≤ TwelveHorizon q h n ∧ TwelvePhaseRealizes A a n C ∧
      (B.endTime S).exactAt n (S.value n + L) ∧
      TraceAt A a n (S.value n + L) B.timing.exit (fun i => (C.ending i).value n) := by
  classical
  let L := B.timing.duration.value n
  change B.timing.guard.holds n ∧
    (leGuard (B.endTime S) (horizon q h)).holds n ∧
    (statusVector B.right P).holds n ∧
    (statusVector B.right (B.preceding P)).holds n ∧
    ((eqGuard (B.endTime S) (horizon q h)).holds n ∨
      ¬ (statusVector B.right (B.code S P).ending).holds n) at hg
  obtain ⟨hL, hpos, hquot, hprior, hend, hexit⟩ := B.timing.correct n hg.1
  have htime : (B.endTime S).exactAt n (S.value n + L) := plus_nat_exact hS hL
  have hbound := (leGuard_iff htime (horizon_exact q h n)).mp hg.2.1
  let D := twelveOrbitDisplacement B.table s
  let m : ℕ → Fin h → ℕ := fun t i => (P i).value n + D t i
  have hpExact (i : Fin h) : (B.preceding P i).exactAt n (m (L - 1) i) :=
    plus_nat_exact (hP i) (hprior i)
  have heExact (i : Fin h) : ((B.code S P).ending i).exactAt n (m L i) :=
    plus_nat_exact (hP i) (hend i)
  have hstartStatus := (statusVector_iff B.right P (fun i => (P i).value n)
    hP (trace_physical_bound hs)).mp hg.2.2.1
  have hpriorBound := statusVector_bound B.right (B.preceding P) (m (L - 1))
    hpExact hg.2.2.2.1
  have hpriorStatus := (statusVector_iff B.right (B.preceding P) (m (L - 1))
    hpExact hpriorBound).mp hg.2.2.2.1
  have hpredict (t : ℕ) (ht : t < L) (i : Fin h) :
      m t i = n + 1 ↔ B.right i = true := by
    have hmono := twelveOrbitDisplacement_mono B.table s i
      (show t ≤ L - 1 by omega)
    have hlow : (P i).value n ≤ m t i := Nat.le_add_right _ _
    have hhigh : m t i ≤ m (L - 1) i := Nat.add_le_add_left hmono _
    by_cases hr : B.right i = true
    · have hstart := (hstartStatus i).mpr hr
      have hlast := (hpriorStatus i).mpr hr
      exact ⟨fun _ => hr, fun _ => by omega⟩
    · have hne : m (L - 1) i ≠ n + 1 :=
        fun he => hr ((hpriorStatus i).mp he)
      have hlt : m (L - 1) i < n + 1 := lt_of_le_of_ne (hpriorBound i) hne
      exact ⟨fun he => (ne_of_lt (lt_of_le_of_lt hhigh hlt) he).elim,
        fun he => (hr he).elim⟩
  have hrun : ∀ t ≤ L, TraceAt A a n (S.value n + t)
      (twelveOrbitState B.table s t) (m t) :=
    trace_orbit A hA a n (S.value n) L B.right B.table B.frozen s
      (fun i => (P i).value n) hs
      (fun t ht H => (trace_status_iff H B.right).mpr (hpredict t ht))
  have hrunEnd := hrun L le_rfl
  have hEndVal (i : Fin h) : ((B.code S P).ending i).value n = m L i :=
    value_of_exact (heExact i)
  have hEndMatch : TraceAt A a n (S.value n + L) B.timing.exit
      (fun i => ((B.code S P).ending i).value n) := by
    refine ⟨hrunEnd.1.trans hexit.symm, ?_⟩
    intro i
    exact (hrunEnd.2 i).trans (hEndVal i).symm
  have hinterval : TwelveIntervalRealizes A a n ((B.code S P).interval n) := by
    constructor
    · intro t ht
      change t < L at ht
      refine ⟨trace A a n (S.value n + t),
        twelvePaddedTrace_reaches A (List.replicate n a) _, ?_⟩
      exact (trace_status_iff (hrun t (Nat.le_of_lt ht)) B.right).mpr (hpredict t ht)
    · intro ht
      change S.value n + L < TwelveHorizon q h n at ht
      have hnot : ¬ (statusVector B.right (B.code S P).ending).holds n := by
        rcases hg.2.2.2.2 with he | he
        · have heq := (eqGuard_iff htime (horizon_exact q h n)).mp he
          omega
        · exact he
      have hnot' : ¬ StatusAt A a n (S.value n + L) B.right := by
        intro H
        apply hnot
        exact (statusVector_iff B.right (B.code S P).ending (m L)
          heExact (trace_physical_bound hrunEnd)).mpr
          ((trace_status_iff hrunEnd B.right).mp H)
      obtain ⟨i, hi⟩ := not_forall.mp hnot'
      exact ⟨trace A a n (S.value n + L),
        twelvePaddedTrace_reaches A (List.replicate n a) _, i, hi⟩
  refine ⟨hpos, hbound, ?_, htime, hEndMatch⟩
  refine ⟨hS, hL, B.frozen, B.periodic, hquot, hP, ?_, hinterval, ?_⟩
  · intro i
    change ((B.code S P).ending i).exactAt n (((B.code S P).ending i).value n) ∧
      ((B.code S P).ending i).value n = m L i
    rw [hEndVal i]
    exact ⟨heExact i, rfl⟩
  · intro t ht
    exact ⟨trace A a n (S.value n + t),
      twelvePaddedTrace_reaches A (List.replicate n a) _,
      (hrun t ht).1, (hrun t ht).2⟩

private theorem interval_status (A : Machine α h q) (hA : Deterministic A)
    (a : α) (n : ℕ) (I : TwelveInterval h)
    (hr : TwelveIntervalRealizes A a n I) (t : ℕ) (ht : t < I.duration) :
    StatusAt A a n (I.start + t) I.right := by
  obtain ⟨c, hc, hs⟩ := hr.1 t ht
  have he := twelvePaddedTrace_eq A hA (List.replicate n a) _ c hc
  rw [he] at hs
  exact hs

private theorem interval_change (A : Machine α h q) (hA : Deterministic A)
    (a : α) (n : ℕ) (I : TwelveInterval h)
    (hr : TwelveIntervalRealizes A a n I)
    (hh : I.start + I.duration < TwelveHorizon q h n) :
    ¬ StatusAt A a n (I.start + I.duration) I.right := by
  obtain ⟨c, hc, i, hi⟩ := hr.2 hh
  rw [twelvePaddedTrace_eq A hA (List.replicate n a) _ c hc] at hi
  exact fun hs => hi (hs i)

/-- A concrete nonfinal phase ends in a strict increase of some
coordinate to the right marker, not in a mere upper-bound equality. -/
theorem interval_marker_hit (A : Machine α h q) (hA : Deterministic A)
    (a : α) (n : ℕ) (I : TwelveInterval h)
    (hr : TwelveIntervalRealizes A a n I) (hL : 0 < I.duration)
    (hh : I.start + I.duration < TwelveHorizon q h n) :
    ∃ i, (trace A a n (I.start + (I.duration - 1))).pos i < n ∧
      (trace A a n (I.start + I.duration)).pos i = n := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp (interval_change A hA a n I hr hh)
  let l := (trace A a n (I.start + (I.duration - 1))).pos i
  let e := (trace A a n (I.start + I.duration)).pos i
  have hl : l ≤ e := twelvePaddedTrace_pos_mono A (List.replicate n a) _ _
    (by omega) i
  have hb := trace_bound A a n (I.start + I.duration) i
  change e ≤ n at hb
  have hsame := interval_status A hA a n I hr (I.duration - 1) (by omega) i
  change (l = n ↔ I.right i = true) at hsame
  change ¬ (e = n ↔ I.right i = true) at hi
  by_cases ht : I.right i = true
  · have heq : e = n := by
      have hll := hsame.mpr ht
      omega
    exact (hi ⟨fun _ => ht, fun _ => heq⟩).elim
  · have heq : e = n := by
      by_contra hn
      exact hi ⟨fun h => (hn h).elim, fun h => (ht h).elim⟩
    have hne : l ≠ n := fun he => ht (hsame.mp he)
    exact ⟨i, by omega, heq⟩

/-- Every concrete realized interval at a symbolically described
entry has an enumerated timing and satisfies its guard. -/
theorem pieces_cover (A : Machine α h q) (hA : Deterministic A) (a : α)
    (s : Fin q) (S : TwelveAffine) (P : Fin h → TwelveAffine) :
    ∃ Bs : List (Piece A a s), ∀ n (I : TwelveInterval h),
      S.exactAt n (S.value n) → (∀ i, (P i).exactAt n ((P i).value n)) →
      TraceAt A a n (S.value n) s (fun i => (P i).value n) →
      I.start = S.value n → 0 < I.duration →
      I.start + I.duration ≤ TwelveHorizon q h n → TwelveIntervalRealizes A a n I →
      ∃ B ∈ Bs, (B.guard S P).holds n ∧ (B.code S P).interval n = I := by
  classical
  have each (right : Fin h → Bool) :
      ∃ Bs : List (Piece A a s), ∀ n (I : TwelveInterval h),
        S.exactAt n (S.value n) → (∀ i, (P i).exactAt n ((P i).value n)) →
        TraceAt A a n (S.value n) s (fun i => (P i).value n) →
        I.start = S.value n → 0 < I.duration →
        I.start + I.duration ≤ TwelveHorizon q h n →
        TwelveIntervalRealizes A a n I → I.right = right →
        ∃ B ∈ Bs, (B.guard S P).holds n ∧ (B.code S P).interval n = I := by
    obtain ⟨F, hF, hper⟩ := twelveOrbitStatement_holds α h q A a right hA
    obtain ⟨u, p, hop⟩ := hper s
    let pack : Timing F s u p → Piece A a s :=
      fun T => ⟨right, F, u, p, hF, hop, T⟩
    refine ⟨(timings S P F s u p hop).map pack, ?_⟩
    intro n I hS hP hs hI hL hbound hreal hright
    let L := I.duration
    let m : ℕ → Fin h → ℕ := fun t i => (P i).value n + twelveOrbitDisplacement F s t i
    have hstatus (t : ℕ) (ht : t < L) : StatusAt A a n (S.value n + t) right := by
      rw [← hI, ← hright]
      exact interval_status A hA a n I hreal t ht
    have hrun : ∀ t ≤ L, TraceAt A a n (S.value n + t)
        (twelveOrbitState F s t) (m t) :=
      trace_orbit A hA a n (S.value n) L right F hF s (fun i => (P i).value n)
        hs (fun t ht _ => hstatus t ht)
    have hb : S.value n + L ≤ TwelveHorizon q h n := by rw [← hI]; exact hbound
    have hevent (hh : S.value n + L < TwelveHorizon q h n) :
        ∃ i, (P i).value n + twelveOrbitDisplacement F s (L - 1) i < n + 1 ∧
          (P i).value n + twelveOrbitDisplacement F s L i = n + 1 := by
      have hh' : I.start + I.duration < TwelveHorizon q h n := by rw [hI]; exact hh
      obtain ⟨i, hi, he⟩ := interval_marker_hit A hA a n I hreal hL hh'
      rw [hI] at hi he
      have hpre : (trace A a n (S.value n + (L - 1))).pos i + 1 = m (L - 1) i :=
        (hrun (L - 1) (Nat.sub_le _ _)).2 i
      have hend : (trace A a n (S.value n + L)).pos i + 1 = m L i :=
        (hrun L le_rfl).2 i
      change (trace A a n (S.value n + (L - 1))).pos i < n at hi
      change (trace A a n (S.value n + L)).pos i = n at he
      exact ⟨i, by change m (L - 1) i < n + 1; rw [← hpre]; omega,
        by change m L i = n + 1; rw [← hend, he]⟩
    obtain ⟨T, hT, hval, hg⟩ := timings_cover S P F s u p hop n L hS hP hL hb hevent
    let B := pack T
    refine ⟨B, List.mem_map.mpr ⟨T, hT, rfl⟩, ?_, ?_⟩
    · obtain ⟨hDur, _, _, hpre, hend, _⟩ := T.correct n hg
      rw [hval] at hDur hpre hend
      have htime : (B.endTime S).exactAt n (S.value n + L) := plus_nat_exact hS hDur
      have hpExact (i : Fin h) : (B.preceding P i).exactAt n (m (L - 1) i) :=
        plus_nat_exact (hP i) (hpre i)
      have heExact (i : Fin h) : ((B.code S P).ending i).exactAt n (m L i) :=
        plus_nat_exact (hP i) (hend i)
      have hsStatus : StatusAt A a n (S.value n) right := by
        have H := hstatus 0 hL
        rw [Nat.add_zero] at H
        exact H
      change T.guard.holds n ∧ (leGuard (B.endTime S) (horizon q h)).holds n ∧
        (statusVector right P).holds n ∧ (statusVector right (B.preceding P)).holds n ∧
        ((eqGuard (B.endTime S) (horizon q h)).holds n ∨
          ¬ (statusVector right (B.code S P).ending).holds n)
      refine ⟨hg, (leGuard_iff htime (horizon_exact q h n)).mpr hb, ?_, ?_, ?_⟩
      · exact (statusVector_iff right P _ hP (trace_physical_bound hs)).mpr
          ((trace_status_iff hs right).mp hsStatus)
      · have hpr := hrun (L - 1) (Nat.sub_le _ _)
        exact (statusVector_iff right (B.preceding P) _ hpExact (trace_physical_bound hpr)).mpr
          ((trace_status_iff hpr right).mp (hstatus (L - 1) (by omega)))
      · by_cases he : S.value n + L = TwelveHorizon q h n
        · exact Or.inl ((eqGuard_iff htime (horizon_exact q h n)).mpr he)
        · right
          intro hh
          have hEnd := hrun L le_rfl
          have hstatusEnd := (trace_status_iff hEnd right).mpr
            ((statusVector_iff right (B.code S P).ending _ heExact
              (trace_physical_bound hEnd)).mp hh)
          rw [← hI, ← hright] at hstatusEnd
          exact interval_change A hA a n I hreal
            (by rw [hI]; exact lt_of_le_of_ne hb he) hstatusEnd
    · cases I with
      | mk st dur rt =>
        change TwelveInterval.mk (S.value n) (T.duration.value n) right =
          TwelveInterval.mk st dur rt
        change st = S.value n at hI
        change rt = right at hright
        change T.duration.value n = dur at hval
        rw [hI, hval, hright]
  let Bs := (Finset.univ : Finset (Fin h → Bool)).toList.flatMap
    (fun right => Classical.choose (each right))
  refine ⟨Bs, ?_⟩
  intro n I hS hP hs hI hL hb hr
  obtain ⟨B, hB, hg, he⟩ := Classical.choose_spec (each I.right)
    n I hS hP hs hI hL hb hr rfl
  exact ⟨B, List.mem_flatMap.mpr ⟨I.right, by simp, hB⟩, hg, he⟩

/-- Sound and complete finite families of suffixes, parameterized
by the affine entry time, positions, and finite entry state. -/
def SuffixFamily (A : Machine α h q) (a : α) (fuel : ℕ)
    (s : Fin q) (S : TwelveAffine) (P : Fin h → TwelveAffine)
    (Ds : List (TwelveDescriptor h q)) : Prop :=
  ∀ n, S.exactAt n (S.value n) →
    (∀ i, (P i).exactAt n ((P i).value n)) →
    TraceAt A a n (S.value n) s (fun i => (P i).value n) →
    (∀ d ∈ Ds, d.guard.holds n →
      d.phases.length ≤ fuel ∧
      TwelvePartition (TwelveHorizon q h n) (S.value n)
        (d.phases.map fun p => p.interval n) ∧
      ∀ p ∈ d.phases, TwelvePhaseRealizes A a n p) ∧
    (∀ Is : List (TwelveInterval h), Is.length ≤ fuel →
      TwelvePartition (TwelveHorizon q h n) (S.value n) Is →
      (∀ I ∈ Is, TwelveIntervalRealizes A a n I) →
      ∃ d ∈ Ds, d.guard.holds n)

private def emptyDescriptor (q h : ℕ) (S : TwelveAffine) : TwelveDescriptor h q :=
  ⟨eqGuard S (horizon q h), []⟩

private def prependPiece {A : Machine α h q} {a : α} {s : Fin q}
    (B : Piece A a s) (S : TwelveAffine) (P : Fin h → TwelveAffine)
    (d : TwelveDescriptor h q) : TwelveDescriptor h q :=
  ⟨.both (B.guard S P) d.guard, B.code S P :: d.phases⟩

/-- Bounded-depth concatenation of finite timing alternatives.
The empty suffix is admitted only at the exact horizon. -/
theorem exists_suffixFamily (A : Machine α h q) (hA : Deterministic A) (a : α)
    (fuel : ℕ) (s : Fin q) (S : TwelveAffine) (P : Fin h → TwelveAffine) :
    ∃ Ds, SuffixFamily A a fuel s S P Ds := by
  classical
  induction fuel generalizing s S P with
  | zero =>
    refine ⟨[emptyDescriptor q h S], ?_⟩
    intro n hS _hP _hs
    constructor
    · intro d hd hg
      have he : d = emptyDescriptor q h S := by simpa using hd
      subst d
      have ht := (eqGuard_iff hS (horizon_exact q h n)).mp hg
      exact ⟨Nat.le_refl 0, ht, fun _ hm => (List.not_mem_nil hm).elim⟩
    · intro Is hlen hpart _hr
      cases Is with
      | nil =>
        exact ⟨emptyDescriptor q h S, by simp,
          (eqGuard_iff hS (horizon_exact q h n)).mpr hpart⟩
      | cons I Is => simp at hlen
  | succ fuel ih =>
    obtain ⟨Bs, hBs⟩ := pieces_cover A hA a s S P
    have sub (B : Piece A a s) :
        ∃ Ds, SuffixFamily A a fuel B.timing.exit (B.endTime S) (B.code S P).ending Ds :=
      ih B.timing.exit (B.endTime S) (B.code S P).ending
    let tails : Piece A a s → List (TwelveDescriptor h q) :=
      fun B => Classical.choose (sub B)
    let Ds := emptyDescriptor q h S ::
      Bs.flatMap (fun B => (tails B).map (prependPiece B S P))
    refine ⟨Ds, ?_⟩
    intro n hS hP hs
    constructor
    · intro d hd hg
      change d ∈ emptyDescriptor q h S ::
        Bs.flatMap (fun B => (tails B).map (prependPiece B S P)) at hd
      rcases List.mem_cons.mp hd with he | hm
      · subst d
        have ht := (eqGuard_iff hS (horizon_exact q h n)).mp hg
        exact ⟨Nat.zero_le _, ht, fun _ hm' => (List.not_mem_nil hm').elim⟩
      · obtain ⟨B, _, hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hm
        change (B.guard S P).holds n ∧ d'.guard.holds n at hg
        obtain ⟨hpos, hb, hr, htime, hmatch⟩ := piece_sound hA B S P n hS hP hs hg.1
        have hv := value_of_exact htime
        have htime' : (B.endTime S).exactAt n ((B.endTime S).value n) := by
          rw [hv]
          exact htime
        have hmatch' : TraceAt A a n ((B.endTime S).value n) B.timing.exit
            (fun i => ((B.code S P).ending i).value n) := by
          rw [hv]
          exact hmatch
        have hsub := Classical.choose_spec (sub B) n htime' (fun i => (hr.2.2.2.2.2.2.1 i).1) hmatch'
        obtain ⟨hlen, hpart, hreal⟩ := hsub.1 d' hd' hg.2
        rw [hv] at hpart
        refine ⟨Nat.succ_le_succ hlen, ⟨rfl, hpos, hb, hpart⟩, ?_⟩
        intro p hp
        change p ∈ B.code S P :: d'.phases at hp
        rcases List.mem_cons.mp hp with he | hp
        · subst p
          exact hr
        · exact hreal p hp
    · intro Is hlen hpart hreal
      cases Is with
      | nil =>
        exact ⟨emptyDescriptor q h S, by simp [Ds],
          (eqGuard_iff hS (horizon_exact q h n)).mpr hpart⟩
      | cons I Is =>
        obtain ⟨hI, hL, hb, htail⟩ := hpart
        obtain ⟨B, hB, hg, he⟩ := hBs n I hS hP hs hI hL
          (by rw [hI]; exact hb) (hreal I (List.mem_cons_self ..))
        obtain ⟨_, _, hr, htime, hmatch⟩ := piece_sound hA B S P n hS hP hs hg
        have hv := value_of_exact htime
        have hdur : (B.code S P).duration.value n = I.duration :=
          congrArg TwelveInterval.duration he
        have htime' : (B.endTime S).exactAt n ((B.endTime S).value n) := by
          rw [hv]
          exact htime
        have hmatch' : TraceAt A a n ((B.endTime S).value n) B.timing.exit
            (fun i => ((B.code S P).ending i).value n) := by
          rw [hv]
          exact hmatch
        have ht' : TwelvePartition (TwelveHorizon q h n) ((B.endTime S).value n) Is := by
          rw [hv, hdur]
          exact htail
        have hsub := Classical.choose_spec (sub B) n htime' (fun i => (hr.2.2.2.2.2.2.1 i).1) hmatch'
        obtain ⟨d, hd, hgd⟩ := hsub.2 Is (by simpa using hlen) ht'
          (fun I' hI' => hreal I' (List.mem_cons_of_mem I hI'))
        refine ⟨prependPiece B S P d, ?_, ⟨hg, hgd⟩⟩
        change prependPiece B S P d ∈ emptyDescriptor q h S ::
          Bs.flatMap (fun B => (tails B).map (prependPiece B S P))
        exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨B, hB, List.mem_map.mpr ⟨d, hd, rfl⟩⟩))

end

end Agafonov.MultiheadLanguage.TwelveCertificate

namespace Agafonov.MultiheadLanguage

open TwelveCertificate

/-- Theorem 12, repaired Lemma 15: a finite guarded affine family
covers the complete padded canonical trajectory up to the horizon. -/
theorem twelveCertificateStatement_holds : twelveCertificateStatement := by
  classical
  intro α h q A a hA
  let S := constant 0
  let P : Fin h → TwelveAffine := fun _ => constant 1
  obtain ⟨Ds, hDs⟩ := exists_suffixFamily A hA a (2 * h + 1) A.start S P
  have root (n : ℕ) :
      S.exactAt n (S.value n) ∧
      (∀ i, (P i).exactAt n ((P i).value n)) ∧
      TraceAt A a n (S.value n) A.start (fun i => (P i).value n) := by
    have hS : S.exactAt n 0 := constant_nat_exact n 0
    have hP (i : Fin h) : (P i).exactAt n 1 := constant_nat_exact n 1
    have hz := value_of_exact hS
    have hv (i : Fin h) := value_of_exact (hP i)
    rw [hz]
    exact ⟨hS, fun i => by rw [hv i]; exact hP i,
      rfl, fun i => (show (trace A a n 0).pos i + 1 = 1 from rfl).trans (hv i).symm⟩
  refine ⟨Ds, ?_, ?_⟩
  · intro n hn
    obtain ⟨Is, hlen, hpart, hr⟩ := twelveMarkerPhasesStatement_holds α h q A a hA n hn
    obtain ⟨hS, hP, hs⟩ := root n
    have hz : S.value n = 0 := value_of_exact (constant_nat_exact n 0)
    exact (hDs n hS hP hs).2 Is hlen (by rw [hz]; exact hpart) hr
  · intro d hd n _hn hg
    obtain ⟨hS, hP, hs⟩ := root n
    have hz : S.value n = 0 := value_of_exact (constant_nat_exact n 0)
    obtain ⟨hlen, hpart, hr⟩ := (hDs n hS hP hs).1 d hd hg
    exact ⟨hlen, by rw [← hz]; exact hpart, hr⟩

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.frozen_trace_step
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.trace_orbit
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.timings_cover
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.piece_sound
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.interval_marker_hit
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.pieces_cover
#print axioms Agafonov.MultiheadLanguage.TwelveCertificate.exists_suffixFamily
#print axioms Agafonov.MultiheadLanguage.twelveCertificateStatement_holds
