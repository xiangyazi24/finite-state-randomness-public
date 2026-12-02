import Agafonov.MatrixNormality.T36CommonRootPacket
import Agafonov.MatrixNormality.T36RationalPolynomialGcdSpec
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Selected-root zero testing for Theorem 36

For Theorem 36 of Bienvenu, Cifuentes, and Gimbert (2026),
a rational packet singles out one simple real root of its modulus.
Euclidean gcd and exact endpoint signs decide whether another rational
polynomial vanishes at that particular root. The construction does not
assume that the packet modulus is irreducible.
-/

namespace Agafonov.T36Exact

open T36RationalPolynomialArray

/-- The selected-root test uses the Euclidean gcd and exact rational
endpoint evaluation. No real-number computation enters this definition.
Theorem 36, exact stationary backend. -/
def selectedRootZero {q m : ℕ} (P : CommonRootPacket q m)
    (a : RatPolyArray) : Bool :=
  let g := (extendedGcd P.f a).g
  decide (evalRat g P.bracket.lo * evalRat g P.bracket.hi < 0)

/-- Rational Horner evaluation commutes with the rational-to-real cast. -/
private theorem evalRat_cast (p : RatPolyArray) (r : ℚ) :
    (evalRat p r : ℝ) = evalReal p (r : ℝ) := by
  induction p with
  | nil =>
      simp [evalRat, evalReal, evalHorner]
  | cons c cs ih =>
      change ((c + r * evalRat cs r : ℚ) : ℝ) =
        (c : ℝ) + (r : ℝ) * evalReal cs (r : ℝ)
      rw [Rat.cast_add, Rat.cast_mul, ih]

private theorem packet_endpoint_product {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) :
    evalReal V.val.f (V.val.bracket.lo : ℝ) *
      evalReal V.val.f (V.val.bracket.hi : ℝ) < 0 := by
  have hrat := packet_endpoint_product_neg V
  have hcast :
      ((evalRat V.val.f V.val.bracket.lo *
        evalRat V.val.f V.val.bracket.hi : ℚ) : ℝ) < 0 := by
    exact_mod_cast hrat
  simpa only [Rat.cast_mul, evalRat_cast] using hcast

private theorem packet_modulus_ne_nil {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) :
    trim V.val.f ≠ [] := by
  intro he
  have hz : evalReal V.val.f (V.val.bracket.lo : ℝ) = 0 := by
    have hh := evalReal_trim V.val.f (V.val.bracket.lo : ℝ)
    rw [he] at hh
    simpa [evalReal, evalHorner] using hh.symm
  have hn :
      evalReal V.val.f (V.val.bracket.lo : ℝ) ≠ 0 :=
    (mul_ne_zero_iff.mp (ne_of_lt (packet_endpoint_product V))).1
  exact hn hz

/-- At the packet root, Euclidean reduction preserves real evaluation.
Theorem 36, selected-root arithmetic. -/
theorem evR_rem_at_packetRoot {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) (a : RatPolyArray) :
    evalReal (divRem a V.val.f).2 (packetTheta V) =
      evalReal a (packetTheta V) := by
  have hdiv := divRem_evalReal_identity a V.val.f
    (packet_modulus_ne_nil V) (packetTheta V)
  have hz := (packetTheta_root V).2.2
  rw [hz, mul_zero, zero_add] at hdiv
  exact hdiv.symm

/-- Polynomial evaluation from the rational coefficient array is
differentiable at every real argument. -/
private theorem evalReal_differentiableAt (p : RatPolyArray) (x : ℝ) :
    DifferentiableAt ℝ (fun y : ℝ => evalReal p y) x := by
  induction p with
  | nil =>
      change DifferentiableAt ℝ (fun _ : ℝ => (0 : ℝ)) x
      exact differentiableAt_const 0
  | cons c cs ih =>
      change DifferentiableAt ℝ
        (fun y : ℝ => (c : ℝ) + y * evalReal cs y) x
      exact (differentiableAt_const (c : ℝ)).add
        (differentiableAt_id.mul ih)

/-- The exhibited GCD cofactor gives an equality of real evaluations. -/
private theorem gcd_factor_eval (f a : RatPolyArray) (x : ℝ) :
    evalReal f x =
      evalReal (extendedGcd f a).quotientLeft x *
        evalReal (extendedGcd f a).g x := by
  calc
    evalReal f x = evalReal (trim f) x :=
      (evalReal_trim f x).symm
    _ = evalReal
        (mul (extendedGcd f a).quotientLeft (extendedGcd f a).g) x := by
          rw [extendedGcd_divides_left f a]
    _ = evalReal (extendedGcd f a).quotientLeft x *
          evalReal (extendedGcd f a).g x :=
      evalReal_mul _ _ x

/-- The unique root of a valid packet agrees with the selected root. -/
private theorem packet_root_eq_theta {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) {x : ℝ}
    (hx : PacketRoot V.val x) : x = packetTheta V := by
  obtain ⟨w, _, hunique⟩ := packetRoot_existsUnique V
  exact (hunique x hx).trans
    (hunique (packetTheta V) (packetTheta_root V)).symm

/-- A zero of the packet modulus in its closed bracket is interior,
because both endpoint values are nonzero. -/
private theorem packet_root_of_closed {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I) (x : ℝ)
    (hx : x ∈ Set.Icc (V.val.bracket.lo : ℝ)
      (V.val.bracket.hi : ℝ))
    (hz : evalReal V.val.f x = 0) :
    PacketRoot V.val x := by
  have he := packet_endpoint_product V
  have hleft : evalReal V.val.f (V.val.bracket.lo : ℝ) ≠ 0 :=
    (mul_ne_zero_iff.mp (ne_of_lt he)).1
  have hright : evalReal V.val.f (V.val.bracket.hi : ℝ) ≠ 0 :=
    (mul_ne_zero_iff.mp (ne_of_lt he)).2
  have hlo : (V.val.bracket.lo : ℝ) < x := by
    rcases lt_or_eq_of_le hx.1 with hh | hh
    · exact hh
    · have hf :
          evalReal V.val.f (V.val.bracket.lo : ℝ) = 0 :=
        (congrArg (evalReal V.val.f) hh).trans hz
      exact False.elim (hleft hf)
  have hhi : x < (V.val.bracket.hi : ℝ) := by
    rcases lt_or_eq_of_le hx.2 with hh | hh
    · exact hh
    · have hf :
          evalReal V.val.f (V.val.bracket.hi : ℝ) = 0 :=
        (congrArg (evalReal V.val.f) hh.symm).trans hz
      exact False.elim (hright hf)
  exact ⟨hlo, hhi, hz⟩

/-- If the gcd vanishes at the packet root, its cofactor in the
packet modulus cannot vanish there as well. Otherwise the product
rule would contradict the simple-root certificate. -/
private theorem gcd_cofactor_ne_zero {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I)
    (a : RatPolyArray) (ha : evalReal a (packetTheta V) = 0) :
    evalReal (extendedGcd V.val.f a).quotientLeft
      (packetTheta V) ≠ 0 := by
  let g := (extendedGcd V.val.f a).g
  let c := (extendedGcd V.val.f a).quotientLeft
  have hr := packetTheta_root V
  have hg : evalReal g (packetTheta V) = 0 :=
    (evalReal_gcd_iff V.val.f a (packetTheta V)).2 ⟨hr.2.2, ha⟩
  have hfun :
      (fun y : ℝ => evalReal V.val.f y) =
        (fun y : ℝ => evalReal c y * evalReal g y) := by
    funext y
    exact gcd_factor_eval V.val.f a y
  have hder :
      deriv (fun y : ℝ => evalReal V.val.f y) (packetTheta V) ≠ 0 := by
    rw [evalReal_deriv]
    exact packetRoot_simple V hr
  rw [hfun, deriv_fun_mul
    (evalReal_differentiableAt c (packetTheta V))
    (evalReal_differentiableAt g (packetTheta V))] at hder
  intro hc
  apply hder
  simp only [hg, mul_zero, zero_add]
  rw [mul_eq_zero]
  exact Or.inl hc

/-- The modulus cofactor cannot vanish anywhere in the closed packet
bracket if the gcd vanishes at the selected root. -/
private theorem gcd_cofactor_ne_zero_on {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I)
    (a : RatPolyArray) (ha : evalReal a (packetTheta V) = 0)
    (x : ℝ)
    (hx : x ∈ Set.Icc (V.val.bracket.lo : ℝ)
      (V.val.bracket.hi : ℝ)) :
    evalReal (extendedGcd V.val.f a).quotientLeft x ≠ 0 := by
  intro hc
  have hf : evalReal V.val.f x = 0 := by
    rw [gcd_factor_eval V.val.f a x, hc, zero_mul]
  have hr := packet_root_of_closed V x hx hf
  have heq := packet_root_eq_theta V hr
  rw [heq] at hc
  exact gcd_cofactor_ne_zero V a ha hc

/-- A continuous polynomial without any zero on a closed interval
has endpoint values whose product is strictly positive. -/
private theorem eval_endpoints_mul_pos (p : RatPolyArray)
    {lo hi : ℝ} (hle : lo ≤ hi)
    (hne : ∀ x ∈ Set.Icc lo hi, evalReal p x ≠ 0) :
    0 < evalReal p lo * evalReal p hi := by
  have hl : evalReal p lo ≠ 0 := hne lo ⟨le_rfl, hle⟩
  have hu : evalReal p hi ≠ 0 := hne hi ⟨hle, le_rfl⟩
  rcases lt_trichotomy (evalReal p lo * evalReal p hi) 0 with hneg | hz | hpos
  · rcases mul_neg_iff.mp hneg with ⟨hp, hn⟩ | ⟨hn, hp⟩
    · obtain ⟨x, hx, hzero⟩ :=
        intermediate_value_Icc' hle
          (evalReal_continuous p).continuousOn ⟨hn.le, hp.le⟩
      exact False.elim (hne x hx hzero)
    · obtain ⟨x, hx, hzero⟩ :=
        intermediate_value_Icc hle
          (evalReal_continuous p).continuousOn ⟨hn.le, hp.le⟩
      exact False.elim (hne x hx hzero)
  · exact False.elim ((mul_ne_zero hl hu) hz)
  · exact hpos

/-- At the packet-selected simple root, gcd vanishing forces
strict endpoint sign opposition, even for reducible moduli. -/
private theorem gcd_endpoints_negative {q m : ℕ}
    {I : T36InputCode q m} (V : ValidPacket I)
    (a : RatPolyArray) (ha : evalReal a (packetTheta V) = 0) :
    evalReal (extendedGcd V.val.f a).g (V.val.bracket.lo : ℝ) *
      evalReal (extendedGcd V.val.f a).g (V.val.bracket.hi : ℝ) < 0 := by
  let g := (extendedGcd V.val.f a).g
  let c := (extendedGcd V.val.f a).quotientLeft
  have hr := packetTheta_root V
  have hle : (V.val.bracket.lo : ℝ) ≤ (V.val.bracket.hi : ℝ) :=
    (hr.1.trans hr.2.1).le
  have hcpos :
      0 < evalReal c (V.val.bracket.lo : ℝ) *
        evalReal c (V.val.bracket.hi : ℝ) :=
    eval_endpoints_mul_pos c hle
      (fun x hx => gcd_cofactor_ne_zero_on V a ha x hx)
  have hfprod := packet_endpoint_product V
  have hfac :
      evalReal V.val.f (V.val.bracket.lo : ℝ) *
        evalReal V.val.f (V.val.bracket.hi : ℝ) =
      (evalReal c (V.val.bracket.lo : ℝ) *
        evalReal c (V.val.bracket.hi : ℝ)) *
        (evalReal g (V.val.bracket.lo : ℝ) *
          evalReal g (V.val.bracket.hi : ℝ)) := by
    rw [gcd_factor_eval V.val.f a (V.val.bracket.lo : ℝ),
      gcd_factor_eval V.val.f a (V.val.bracket.hi : ℝ)]
    ring
  rw [hfac] at hfprod
  rcases mul_neg_iff.mp hfprod with ⟨_, hn⟩ | ⟨hn, _⟩
  · exact hn
  · exact False.elim ((not_lt_of_ge hcpos.le) hn)

/-- The signed rational gcd-endpoint test decides vanishing at precisely
the real root selected by the valid packet.
Theorem 36 of Bienvenu, Cifuentes, and Gimbert (2026). -/
theorem selectedRootZero_correct {q m : ℕ} {I : T36InputCode q m}
    (V : ValidPacket I) (a : RatPolyArray) :
    selectedRootZero V.val a = true ↔
      evalReal a (packetTheta V) = 0 := by
  let g := (extendedGcd V.val.f a).g
  constructor
  · intro h
    have hrat :
        evalRat g V.val.bracket.lo *
          evalRat g V.val.bracket.hi < 0 := by
      simpa only [selectedRootZero, decide_eq_true_eq] using h
    have hcast :
        ((evalRat g V.val.bracket.lo *
          evalRat g V.val.bracket.hi : ℚ) : ℝ) < 0 := by
      exact_mod_cast hrat
    have hgprod :
        evalReal g (V.val.bracket.lo : ℝ) *
          evalReal g (V.val.bracket.hi : ℝ) < 0 := by
      simpa only [Rat.cast_mul, evalRat_cast] using hcast
    have hle : (V.val.bracket.lo : ℝ) ≤
        (V.val.bracket.hi : ℝ) :=
      ((packetTheta_root V).1.trans (packetTheta_root V).2.1).le
    have hroot : ∃ x ∈ Set.Icc (V.val.bracket.lo : ℝ)
        (V.val.bracket.hi : ℝ), evalReal g x = 0 := by
      rcases mul_neg_iff.mp hgprod with ⟨hp, hn⟩ | ⟨hn, hp⟩
      · exact intermediate_value_Icc' hle
          (evalReal_continuous g).continuousOn ⟨hn.le, hp.le⟩
      · exact intermediate_value_Icc hle
          (evalReal_continuous g).continuousOn ⟨hn.le, hp.le⟩
    obtain ⟨x, hx, hgx⟩ := hroot
    have hvalues := (evalReal_gcd_iff V.val.f a x).mp hgx
    have hpacket : PacketRoot V.val x :=
      packet_root_of_closed V x hx hvalues.1
    have hselected := packet_root_eq_theta V hpacket
    rw [hselected] at hvalues
    exact hvalues.2
  · intro ha
    have hgprod := gcd_endpoints_negative V a ha
    have hrat :
        evalRat g V.val.bracket.lo *
          evalRat g V.val.bracket.hi < 0 := by
      have hcast :
          ((evalRat g V.val.bracket.lo *
            evalRat g V.val.bracket.hi : ℚ) : ℝ) < 0 := by
        simpa only [Rat.cast_mul, evalRat_cast] using hgprod
      exact_mod_cast hcast
    change decide (evalRat g V.val.bracket.lo *
      evalRat g V.val.bracket.hi < 0) = true
    exact decide_eq_true_eq.mpr hrat

end Agafonov.T36Exact

#print axioms Agafonov.T36Exact.evR_rem_at_packetRoot
#print axioms Agafonov.T36Exact.selectedRootZero_correct
