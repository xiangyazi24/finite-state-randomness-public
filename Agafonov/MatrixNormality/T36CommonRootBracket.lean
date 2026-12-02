import Agafonov.MatrixNormality.T36CommonRootExistence
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational brackets for a common algebraic root

Theorem 36 of Bienvenu, Cifuentes, and Gimbert (2026).

A primitive generator supplies a monic simple-root modulus and
polynomial representatives of the decoded entries. Rational coefficient
arrays retain that algebraic information, while continuity of interval
Horner arithmetic at a diagonal point supplies strict enclosing
bounds on a single rational bracket.
-/

namespace Agafonov.T36Exact

open T36RationalPolynomialArray
open Filter
open Topology

private theorem arrayMonomial (n : ℕ) (a : ℚ) :
    toPolynomial (List.replicate n 0 ++ [a]) =
      Polynomial.monomial n a := by
  induction n with
  | zero =>
      simp [toPolynomial, Polynomial.monomial_zero_left]
  | succ n ih =>
      change Polynomial.C 0 +
          Polynomial.X * toPolynomial (List.replicate n 0 ++ [a]) =
        Polynomial.monomial (n + 1) a
      rw [ih]
      simp only [map_zero, zero_add]
      rw [← Polynomial.monomial_one_one_eq_X,
        Polynomial.monomial_mul_monomial]
      simp [Nat.add_comm]

/-- Every rational polynomial has a constant-first rational array. -/
theorem polynomialArray_exists (p : Polynomial ℚ) :
    ∃ a : RatPolyArray, toPolynomial a = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      refine ⟨add a b, ?_⟩
      rw [toPolynomial_add, ha, hb]
  | monomial n a =>
      exact ⟨List.replicate n 0 ++ [a], arrayMonomial n a⟩

private theorem arrayCoefficient (a : RatPolyArray) :
    ∀ n, (toPolynomial a).coeff n = a.getD n 0 := by
  induction a with
  | nil =>
      intro n
      simp [toPolynomial]
  | cons c cs ih =>
      intro n
      cases n with
      | zero =>
          simp [toPolynomial, Polynomial.coeff_add]
      | succ n =>
          simp only [toPolynomial, Polynomial.coeff_add,
            Polynomial.coeff_C_succ, Polynomial.coeff_X_mul,
            List.getD_cons_succ, zero_add]
          exact ih n

private theorem arrayLeadingCoefficient (a : RatPolyArray) :
    (toPolynomial a).coeff (a.length - 1) = lead a := by
  rw [arrayCoefficient]
  simp only [lead, List.getD_eq_getElem?_getD,
    List.getLast?_eq_getElem?]

private theorem arrayDegree_lt_length (a : RatPolyArray)
    (ha : a ≠ []) :
    (toPolynomial a).natDegree < a.length := by
  have hlen : 0 < a.length := List.length_pos_of_ne_nil ha
  have hle : (toPolynomial a).natDegree ≤ a.length - 1 := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [arrayCoefficient]
    have hnone : a[n]? = none :=
      List.getElem?_eq_none_iff.mpr (by omega : a.length ≤ n)
    rw [List.getD_eq_getElem?_getD, hnone]
    rfl
  omega

private theorem arrayTrimLead_nonzero :
    ∀ a : RatPolyArray, trim a ≠ [] → lead (trim a) ≠ 0 := by
  intro a
  induction a with
  | nil =>
      intro h
      exact (h rfl).elim
  | cons c cs ih =>
      intro h
      by_cases hzero : trim cs = [] ∧ c = 0
      · have hnil : trim (c :: cs) = [] := by
          change (if trim cs = [] ∧ c = 0 then [] else c :: trim cs) = []
          rw [if_pos hzero]
        exact (h hnil).elim
      · have hcons : trim (c :: cs) = c :: trim cs := by
          change (if trim cs = [] ∧ c = 0 then [] else c :: trim cs) =
            c :: trim cs
          rw [if_neg hzero]
        rw [hcons]
        cases ht : trim cs with
        | nil =>
            have hc : c ≠ 0 := by
              intro hc
              exact hzero ⟨ht, hc⟩
            simpa [lead, ht] using hc
        | cons d ds =>
            have htail : lead (trim cs) ≠ 0 :=
              ih (by rw [ht]; simp)
            rw [ht] at htail
            change (c :: d :: ds).getLast?.getD 0 ≠ 0
            rw [List.getLast?_cons_of_ne_nil (by simp)]
            exact htail

private theorem arrayTrimDegreeLeading (a : RatPolyArray)
    (ha : trim a ≠ []) :
    (toPolynomial a).natDegree + 1 = (trim a).length ∧
      (toPolynomial a).leadingCoeff = lead (trim a) := by
  let t : RatPolyArray := trim a
  have ht : t ≠ [] := ha
  have hlen : (toPolynomial t).natDegree < t.length :=
    arrayDegree_lt_length t ht
  have hle : (toPolynomial t).natDegree ≤ t.length - 1 := by
    omega
  have hlast : (toPolynomial t).coeff (t.length - 1) ≠ 0 := by
    rw [arrayLeadingCoefficient]
    exact arrayTrimLead_nonzero a ha
  have hdegree : (toPolynomial t).natDegree = t.length - 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle hlast
  have hrep : toPolynomial t = toPolynomial a := toPolynomial_trim a
  constructor
  · rw [← hrep, hdegree]
    dsimp [t]
    have htpos : 0 < (trim a).length :=
      List.length_pos_of_ne_nil ha
    omega
  · rw [← hrep, ← Polynomial.coeff_natDegree, hdegree]
    exact arrayLeadingCoefficient t

private theorem arrayTrim_nonempty_of_monic (a : RatPolyArray)
    (h : (toPolynomial a).Monic) : trim a ≠ [] := by
  intro he
  have hp : toPolynomial a = 0 := by
    rw [← toPolynomial_trim a, he]
    rfl
  exact h.ne_zero hp

private theorem arrayMonicShape (a : RatPolyArray)
    (hmonic : (toPolynomial a).Monic)
    (hdegree : 0 < (toPolynomial a).natDegree) :
    1 < (trim a).length ∧ lead (trim a) = 1 := by
  have hnonempty := arrayTrim_nonempty_of_monic a hmonic
  obtain ⟨hlen, hlead⟩ := arrayTrimDegreeLeading a hnonempty
  constructor
  · omega
  · exact hlead.symm.trans hmonic

private theorem arrayTrim_zero_of_rep_zero :
    ∀ a : RatPolyArray, toPolynomial a = 0 → trim a = [] := by
  intro a
  induction a with
  | nil =>
      intro _
      rfl
  | cons c cs ih =>
      intro hp
      have hc : c = 0 := by
        have he := congrArg (fun p : Polynomial ℚ => p.eval 0) hp
        simpa [toPolynomial] using he
      have htail : toPolynomial cs = 0 := by
        have hx : Polynomial.X * toPolynomial cs = 0 := by
          simpa [toPolynomial, hc] using hp
        exact (mul_eq_zero.mp hx).resolve_left Polynomial.X_ne_zero
      have ht := ih htail
      simp [trim, hc, ht]

private theorem arrayComposition (p q : RatPolyArray) :
    toPolynomial (compose p q) =
      (toPolynomial p).comp (toPolynomial q) := by
  induction p with
  | nil =>
      simp [compose, toPolynomial]
  | cons c cs ih =>
      change toPolynomial (add [c] (mul q (compose cs q))) =
        (Polynomial.C c + Polynomial.X * toPolynomial cs).comp
          (toPolynomial q)
      rw [toPolynomial_add, toPolynomial_mul, ih]
      simp [toPolynomial, Polynomial.add_comp, Polynomial.mul_comp]

/-- A monic rational-array divisor produces an empty canonical
remainder whenever its polynomial divides the dividend. -/
theorem arrayRemainder_zero_of_dvd (p f : RatPolyArray)
    (hf : (toPolynomial f).Monic)
    (hdiv : toPolynomial f ∣ toPolynomial p) :
    trim (divRem p f).2 = [] := by
  have hnonempty : trim f ≠ [] := arrayTrim_nonempty_of_monic f hf
  let r := (divRem p f).2
  have hbound : r.length < (trim f).length := by
    exact divRem_remainder_lt p f hnonempty
  have hidentity :
      toPolynomial p =
        toPolynomial (divRem p f).1 * toPolynomial f +
          toPolynomial r := by
    have h := congrArg toPolynomial (divRem_identity p f hnonempty)
    rw [toPolynomial_trim, toPolynomial_add, toPolynomial_mul] at h
    exact h
  have hrDvd : toPolynomial f ∣ toPolynomial r := by
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k - toPolynomial (divRem p f).1, ?_⟩
    calc
      toPolynomial r =
          toPolynomial p -
            toPolynomial (divRem p f).1 * toPolynomial f := by
              rw [hidentity]
              ring
      _ = toPolynomial f *
          (k - toPolynomial (divRem p f).1) := by
            rw [hk]
            ring
  have hrzero : toPolynomial r = 0 := by
    by_contra hr
    have hrlist : r ≠ [] := by
      intro he
      apply hr
      rw [he]
      rfl
    have hrlength := arrayDegree_lt_length r hrlist
    have hflen := (arrayTrimDegreeLeading f hnonempty).1
    have hlt : (toPolynomial r).natDegree <
        (toPolynomial f).natDegree := by
      omega
    exact (hf.not_dvd_of_natDegree_lt hr hlt) hrDvd
  exact arrayTrim_zero_of_rep_zero r hrzero

private theorem arrayRealValue (a : RatPolyArray) (x : ℝ) :
    evalReal a x = Polynomial.aeval x (toPolynomial a) := by
  induction a with
  | nil =>
      simp [evalReal, evalHorner, toPolynomial]
  | cons c cs ih =>
      change (c : ℝ) + x * evalReal cs x =
        Polynomial.aeval x (Polynomial.C c + Polynomial.X * toPolynomial cs)
      rw [ih]
      simp

private theorem arrayRatValue (a : RatPolyArray) (x : ℚ) :
    evalReal a (x : ℝ) = (evalRat a x : ℝ) := by
  induction a with
  | nil =>
      simp [evalReal, evalRat, evalHorner]
  | cons c cs ih =>
      change (c : ℝ) + (x : ℝ) * evalReal cs (x : ℝ) =
        ((c + x * evalRat cs x : ℚ) : ℝ)
      rw [ih]
      push_cast
      ring

private theorem intervalBounds_eventually
    (p : RatPolyArray) (x lo hi : ℝ)
    (hlo : lo < evalReal p x) (hhi : evalReal p x < hi) :
    ∀ᶠ b in 𝓝 (x, x),
      lo < (intervalHornerReal p b).1 ∧
        (intervalHornerReal p b).2 < hi := by
  have hc := intervalHornerReal_continuous p
  have hdiag := intervalHornerReal_diag p x
  have hl : lo < (intervalHornerReal p (x, x)).1 := by
    rw [hdiag]
    exact hlo
  have hu : (intervalHornerReal p (x, x)).2 < hi := by
    rw [hdiag]
    exact hhi
  have hleft :
      ∀ᶠ b in 𝓝 (x, x), lo < (intervalHornerReal p b).1 :=
    (isOpen_lt continuous_const hc.fst).mem_nhds hl
  have hright :
      ∀ᶠ b in 𝓝 (x, x), (intervalHornerReal p b).2 < hi :=
    (isOpen_lt hc.snd continuous_const).mem_nhds hu
  exact hleft.and hright

/-- Every neighborhood of a diagonal real pair contains a
rational pair with the first coordinate below and the second above. -/
theorem rationalBracket_of_eventually (x : ℝ)
    (P : ℝ × ℝ → Prop)
    (hP : ∀ᶠ b in 𝓝 (x, x), P b) :
    ∃ l u : ℚ,
      (l : ℝ) < x ∧ x < (u : ℝ) ∧
        P ((l : ℝ), (u : ℝ)) := by
  have hmem : {b : ℝ × ℝ | P b} ∈ 𝓝 (x, x) := hP
  obtain ⟨U, hU, V, hV, hsub⟩ :=
    mem_nhds_prod_iff.mp hmem
  obtain ⟨a, _b, ⟨ha, _hb⟩, hUs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨_c, d, ⟨_hc, hd⟩, hVs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨l, hal, hlx⟩ := exists_rat_btwn ha
  obtain ⟨u, hxu, hud⟩ := exists_rat_btwn hd
  refine ⟨l, u, hlx, hxu, ?_⟩
  have hpair : ((l : ℝ), (u : ℝ)) ∈ U ×ˢ V := by
    rw [Set.mem_prod]
    constructor
    · apply hUs
      change a < (l : ℝ) ∧ (l : ℝ) < _b
      exact ⟨hal, hlx.trans _hb⟩
    · apply hVs
      change _c < (u : ℝ) ∧ (u : ℝ) < d
      exact ⟨_hc.trans hxu, hud⟩
  exact hsub hpair

private theorem certificateDerivativeSign (f : RatPolyArray)
    (x : ℝ) (hx : evalReal (derivative f) x ≠ 0) :
    ∀ᶠ b in 𝓝 (x, x),
      0 < (intervalHornerReal (derivative f) b).1 ∨
        (intervalHornerReal (derivative f) b).2 < 0 := by
  have hc := intervalHornerReal_continuous (derivative f)
  have hdiag := intervalHornerReal_diag (derivative f) x
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have h : (intervalHornerReal (derivative f) (x, x)).2 < 0 := by
      rw [hdiag]
      exact hneg
    have hevent : ∀ᶠ b in 𝓝 (x, x),
        (intervalHornerReal (derivative f) b).2 < 0 :=
      (isOpen_lt hc.snd continuous_const).mem_nhds h
    exact hevent.mono (fun _ hz => Or.inr hz)
  · have h : 0 < (intervalHornerReal (derivative f) (x, x)).1 := by
      rw [hdiag]
      exact hpos
    have hevent : ∀ᶠ b in 𝓝 (x, x),
        0 < (intervalHornerReal (derivative f) b).1 :=
      (isOpen_lt continuous_const hc.fst).mem_nhds h
    exact hevent.mono (fun _ hz => Or.inl hz)

private theorem aevalFromField {q m : ℕ}
    (I : T36InputCode q m) (z : inputEntryField I)
    (p : Polynomial ℚ) :
    Polynomial.aeval (z : ℝ) p =
      ((Polynomial.aeval z p : inputEntryField I) : ℝ) :=
  Polynomial.aeval_algHom_apply
    (IntermediateField.val (inputEntryField I)) z p

private theorem endpointSign_of_bracket
    (f : RatPolyArray) (B : QBounds) (x : ℝ)
    (hleft : (B.lo : ℝ) < x)
    (hright : x < (B.hi : ℝ))
    (hroot : evalReal f x = 0)
    (hder : (intervalHorner (derivative f) B).excludesZero = true) :
    evalRat f B.lo * evalRat f B.hi < 0 := by
  have hsign :
      (intervalHorner (derivative f) B).hi < 0 ∨
        0 < (intervalHorner (derivative f) B).lo := by
    simpa only [QBounds.excludesZero, decide_eq_true_eq] using hder
  have horder : (B.lo : ℝ) ≤ (B.hi : ℝ) :=
    hleft.le.trans hright.le
  have hL : (B.lo : ℝ) ∈ Set.Icc (B.lo : ℝ) (B.hi : ℝ) :=
    ⟨le_rfl, horder⟩
  have hX : x ∈ Set.Icc (B.lo : ℝ) (B.hi : ℝ) :=
    ⟨hleft.le, hright.le⟩
  have hU : (B.hi : ℝ) ∈ Set.Icc (B.lo : ℝ) (B.hi : ℝ) :=
    ⟨horder, le_rfl⟩
  have hc : ContinuousOn (fun y : ℝ => evalReal f y)
      (Set.Icc (B.lo : ℝ) (B.hi : ℝ)) :=
    (evalReal_continuous f).continuousOn
  have hproduct :
      evalReal f (B.lo : ℝ) * evalReal f (B.hi : ℝ) < 0 := by
    rcases hsign with hn | hp
    · have hneg (y : ℝ) (hy : y ∈ Set.Icc (B.lo : ℝ) (B.hi : ℝ)) :
          evalReal (derivative f) y < 0 := by
        have hb := intervalHorner_sound (derivative f) B y hy.1 hy.2
        have hnr : ((intervalHorner (derivative f) B).hi : ℝ) < 0 := by
          exact_mod_cast hn
        exact hb.2.trans_lt hnr
      have hanti :
          StrictAntiOn (evalReal f)
            (Set.Icc (B.lo : ℝ) (B.hi : ℝ)) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hc
        intro y hy
        rw [interior_Icc] at hy
        rw [evalReal_deriv]
        exact hneg y ⟨hy.1.le, hy.2.le⟩
      have hpos : 0 < evalReal f (B.lo : ℝ) := by
        have ht := hanti hL hX hleft
        rw [hroot] at ht
        exact ht
      have hneg' : evalReal f (B.hi : ℝ) < 0 := by
        have ht := hanti hX hU hright
        rw [hroot] at ht
        exact ht
      exact mul_neg_of_pos_of_neg hpos hneg'
    · have hpos (y : ℝ) (hy : y ∈ Set.Icc (B.lo : ℝ) (B.hi : ℝ)) :
          0 < evalReal (derivative f) y := by
        have hb := intervalHorner_sound (derivative f) B y hy.1 hy.2
        have hpr : (0 : ℝ) <
            ((intervalHorner (derivative f) B).lo : ℝ) := by
          exact_mod_cast hp
        exact hpr.trans_le hb.1
      have hmono :
          StrictMonoOn (evalReal f)
            (Set.Icc (B.lo : ℝ) (B.hi : ℝ)) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc
        intro y hy
        rw [interior_Icc] at hy
        rw [evalReal_deriv]
        exact hpos y ⟨hy.1.le, hy.2.le⟩
      have hneg' : evalReal f (B.lo : ℝ) < 0 := by
        have ht := hmono hL hX hleft
        rw [hroot] at ht
        exact ht
      have hpos' : 0 < evalReal f (B.hi : ℝ) := by
        have ht := hmono hX hU hright
        rw [hroot] at ht
        exact ht
      exact mul_neg_of_neg_of_pos hneg' hpos'
  have hr :
      ((evalRat f B.lo : ℚ) : ℝ) *
        ((evalRat f B.hi : ℚ) : ℝ) < 0 := by
    rw [← arrayRatValue, ← arrayRatValue]
    exact hproduct
  exact_mod_cast hr

/-- The primitive polynomial witness admits an exact rational
bracket accepted by all shape, derivative, coordinate and
composition checks. -/
theorem exists_commonRootCertificate {q m : ℕ}
    (I : T36InputCode q m)
    (W : PrimitivePolynomialWitness I) :
    Nonempty (CommonRootCertificate I W) := by
  classical
  let P : Polynomial ℚ := minpoly ℚ W.theta
  obtain ⟨f, hf⟩ := polynomialArray_exists P
  have hcoordRep :
      ∀ k : EntryIndex q m,
        ∃ g : RatPolyArray, toPolynomial g = W.coordinate k := by
    intro k
    exact polynomialArray_exists (W.coordinate k)
  choose g hg using hcoordRep
  let coord : Fin q → Fin m → Fin m → RatPolyArray :=
    fun a i j => g (a, (i, j))
  have hproperties := primitivePolynomialWitness_modulus_properties W
  have hmonic : (toPolynomial f).Monic := by
    rw [hf]
    exact hproperties.1
  have hdegree : 0 < (toPolynomial f).natDegree := by
    rw [hf]
    exact hproperties.2.1
  have hshape := arrayMonicShape f hmonic hdegree
  have hrem (a : Fin q) (i j : Fin m) :
      trim (divRem
        (compose (ofInteger (I.entries.entries a i j).polynomial)
          (coord a i j)) f).2 = [] := by
    apply arrayRemainder_zero_of_dvd _ f hmonic
    rw [arrayComposition, hf]
    change P ∣
      (toPolynomial (ofInteger (inputEntryCode I (a, (i, j))).polynomial)).comp
        (toPolynomial (g (a, (i, j))))
    rw [hg (a, (i, j))]
    exact primitivePolynomialWitness_composition_dvd W (a, (i, j))
  let x : ℝ := (W.theta : ℝ)
  have hrootPoly : Polynomial.aeval x P = 0 := by
    change Polynomial.aeval (W.theta : ℝ)
      (minpoly ℚ W.theta) = 0
    rw [aevalFromField I W.theta (minpoly ℚ W.theta),
      hproperties.2.2.1]
    rfl
  have hderPoly : Polynomial.aeval x P.derivative ≠ 0 := by
    change Polynomial.aeval (W.theta : ℝ)
      (minpoly ℚ W.theta).derivative ≠ 0
    rw [aevalFromField I W.theta (minpoly ℚ W.theta).derivative]
    intro hz
    have hz' : Polynomial.aeval W.theta
        (minpoly ℚ W.theta).derivative = 0 := by
      apply (IntermediateField.val (inputEntryField I)).injective
      simpa using hz
    exact hproperties.2.2.2 hz'
  have hroot : evalReal f x = 0 := by
    rw [arrayRealValue, hf]
    exact hrootPoly
  have hder : evalReal (derivative f) x ≠ 0 := by
    rw [arrayRealValue, derivative_polynomial, hf]
    exact hderPoly
  have hcoordValue (k : EntryIndex q m) :
      evalReal (g k) x = inputEntryValue I k := by
    calc
      evalReal (g k) x = Polynomial.aeval x (toPolynomial (g k)) :=
        arrayRealValue (g k) x
      _ = Polynomial.aeval x (W.coordinate k) := by rw [hg k]
      _ = ((Polynomial.aeval W.theta (W.coordinate k) :
          inputEntryField I) : ℝ) := aevalFromField I W.theta (W.coordinate k)
      _ = ((inputEntryElement I k : inputEntryField I) : ℝ) := by
        rw [W.coordinate_eq k]
      _ = inputEntryValue I k := rfl
  have hcoords :
      ∀ᶠ v in 𝓝 (x, x), ∀ k : EntryIndex q m,
        ((inputEntryCode I k).lower : ℝ) <
          (intervalHornerReal (g k) v).1 ∧
        (intervalHornerReal (g k) v).2 <
          ((inputEntryCode I k).upper : ℝ) := by
    rw [Filter.eventually_all]
    intro k
    have hc := (inputEntryCode I k).decode_isRoot
    have hlow : ((inputEntryCode I k).lower : ℝ) <
        evalReal (g k) x := by
      rw [hcoordValue k]
      exact hc.1
    have hupp : evalReal (g k) x <
        ((inputEntryCode I k).upper : ℝ) := by
      rw [hcoordValue k]
      exact hc.2.1
    exact intervalBounds_eventually (g k) x
      ((inputEntryCode I k).lower : ℝ)
      ((inputEntryCode I k).upper : ℝ) hlow hupp
  have hsafe :
      ∀ᶠ v in 𝓝 (x, x),
        (0 < (intervalHornerReal (derivative f) v).1 ∨
          (intervalHornerReal (derivative f) v).2 < 0) ∧
        ∀ k : EntryIndex q m,
          ((inputEntryCode I k).lower : ℝ) <
            (intervalHornerReal (g k) v).1 ∧
          (intervalHornerReal (g k) v).2 <
            ((inputEntryCode I k).upper : ℝ) :=
    (certificateDerivativeSign f x hder).and hcoords
  obtain ⟨l, u, hlx, hxu, hdsign, hc⟩ :=
    rationalBracket_of_eventually x _ hsafe
  let B : QBounds := ⟨l, u⟩
  have hB : B.lo < B.hi := by
    change l < u
    have hreal : (l : ℝ) < (u : ℝ) := hlx.trans hxu
    exact_mod_cast hreal
  have hderB : (intervalHorner (derivative f) B).excludesZero = true := by
    have hR := intervalHornerReal_rat (derivative f) B
    change 0 < (intervalHornerReal (derivative f)
        ((B.lo : ℝ), (B.hi : ℝ))).1 ∨
      (intervalHornerReal (derivative f)
        ((B.lo : ℝ), (B.hi : ℝ))).2 < 0 at hdsign
    rw [hR] at hdsign
    dsimp only at hdsign
    change decide ((intervalHorner (derivative f) B).hi < 0 ∨
      0 < (intervalHorner (derivative f) B).lo) = true
    apply decide_eq_true
    rcases hdsign with hp | hn
    · right
      exact_mod_cast hp
    · left
      exact_mod_cast hn
  have hcoordB (a : Fin q) (i j : Fin m) :
      (I.entries.entries a i j).lower <
          (intervalHorner (coord a i j) B).lo ∧
        (intervalHorner (coord a i j) B).hi <
          (I.entries.entries a i j).upper := by
    have hk := hc (a, (i, j))
    change
      ((I.entries.entries a i j).lower : ℝ) <
        (intervalHornerReal (coord a i j)
          ((B.lo : ℝ), (B.hi : ℝ))).1 ∧
      (intervalHornerReal (coord a i j)
          ((B.lo : ℝ), (B.hi : ℝ))).2 <
        ((I.entries.entries a i j).upper : ℝ) at hk
    rw [intervalHornerReal_rat] at hk
    dsimp only at hk
    constructor
    · exact_mod_cast hk.1
    · exact_mod_cast hk.2
  have hendpoint : evalRat f B.lo * evalRat f B.hi < 0 :=
    endpointSign_of_bracket f B x hlx hxu hroot hderB
  refine ⟨{
    f := f
    bracket := B
    coord := coord
    modulus_representation := hf
    coordinate_representation := fun a i j => hg (a, (i, j))
    nonconstant := hshape.1
    monic := hshape.2
    bracket_nonempty := hB
    endpoint_sign := hendpoint
    derivative_excludes := hderB
    coordinate_lower := fun a i j => (hcoordB a i j).1
    coordinate_upper := fun a i j => (hcoordB a i j).2
    composition_remainder := hrem
  }⟩

end Agafonov.T36Exact

#print axioms Agafonov.T36Exact.polynomialArray_exists
#print axioms Agafonov.T36Exact.arrayRemainder_zero_of_dvd
#print axioms Agafonov.T36Exact.rationalBracket_of_eventually
#print axioms Agafonov.T36Exact.exists_commonRootCertificate


