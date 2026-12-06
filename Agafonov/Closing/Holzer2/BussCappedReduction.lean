module
public import Agafonov.Closing.Holzer2.BussRulerAddress
public import Agafonov.Closing.Holzer2.BussControlResume
public import Agafonov.Closing.Holzer2.BussTapeEmbed
public import Agafonov.Closing.Holzer2.CanonicalAddressBound
@[expose] public section

/-!
# Compose bounded canonical addressing with symbol evaluation

Buss (1987), Sections 2–3, and Holzer (2002), Lemma 7.
The ruler and capped prefix supply quotient digits and a finite
remainder. The suffix machine sees a stopped prefix configuration.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

/-- The ruler-derived cutoff fits a polynomial output's full bit width. -/
theorem bussRulerPolynomialBound (n C p : ℕ) :
    C * (n + 1) ^ p ≤ 2 ^ ((p + 1) * bussRulerExponent n + (C + p)) := by
  let e := bussRulerExponent n
  have he : n ≤ 2 ^ e := (bussRulerExponent_spec n).1
  have hb : n + 1 ≤ 2 ^ (e + 1) := by
    rw [pow_succ']
    have := Nat.two_pow_pos e
    omega
  have hc : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  change C * (n + 1) ^ p ≤ 2 ^ ((p + 1) * e + (C + p))
  calc
    _ ≤ 2 ^ C * (2 ^ (e + 1)) ^ p := Nat.mul_le_mul hc (Nat.pow_le_pow_left hb _)
    _ = 2 ^ (C + (e + 1) * p) := by rw [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm e p]
        omega)

abbrev bussRulerRoutine (F C : ℕ) : BussRoutine 1 3 (bussRulerAddress F C).control :=
  BussRoutine.ofMachine (bussRulerAddress F C)

def bussPrefixEmbedding {T : ℕ} (hT : 5 ≤ T + 2) : Fin 5 ↪ Fin (T + 2) :=
  ⟨Fin.castLE hT, fun _ _ he => Fin.ext (congrArg (fun i : Fin (T + 2) => i.val) he)⟩

/-- The addressing prefix uses the first five tapes of the composite. -/
def bussCappedPrefix (F C : ℕ) {T : ℕ} (hT : 5 ≤ T + 2) :
    BussRoutine 1 T (bussRulerAddress F C).control :=
  (bussRulerRoutine F C).embedTapes (bussPrefixEmbedding hT)

/-- The supplied exit of the prefix, with unused tapes initially blank. -/
def bussCappedPrefixExit (F C : ℕ) {T : ℕ} (hT : 5 ≤ T + 2) (candidate : Option Bool)
    (address quotient : List Bool) (e mirror : ℕ) (rem : Fin 3) (overlong : Bool) :
    HolzerLogtimeConfig (bussCappedPrefix F C hT).toMachine :=
  bussTapeEmbedConfig (bussRulerRoutine F C) (bussPrefixEmbedding hT)
    (bussRulerAddressExit F C candidate address quotient e mirror rem overlong)
    (fun _ => 0) (fun _ _ => none)

/-- The first five tapes at the embedded exit are those of the
bounded sweep. -/
theorem bussCappedPrefixExit_lower (F C : ℕ) {T : ℕ} (hT : 5 ≤ T + 2) (candidate : Option Bool)
    (address quotient : List Bool) (e mirror : ℕ) (rem : Fin 3) (overlong : Bool) (i : Fin 5) :
    let z := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overlong
    let v := bussRulerAddressExit F C candidate address quotient e mirror rem overlong
    z.head (i.castLE hT) = v.head i ∧ z.cells (i.castLE hT) = v.cells i :=
  bussTapeEmbedConfig_image (bussRulerRoutine F C) (bussPrefixEmbedding hT)
    (bussRulerAddressExit F C candidate address quotient e mirror rem overlong)
    (fun _ => 0) (fun _ _ => none) i

/-- The cap leaves every additional tape blank with its head at zero. -/
theorem bussCappedPrefixExit_upper (F C : ℕ) {T : ℕ} (hT : 5 ≤ T + 2) (candidate : Option Bool)
    (address quotient : List Bool) (e mirror : ℕ) (rem : Fin 3) (overlong : Bool)
    (i : Fin (T + 2)) (hi : 5 ≤ i.val) :
    let z := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overlong
    z.head i = 0 ∧ z.cells i = fun _ => none := by
  apply bussTapeEmbedConfig_outside (bussRulerRoutine F C) (bussPrefixEmbedding hT)
  rintro ⟨j, hj⟩
  have hval : j.val = i.val := congrArg (fun x : Fin (T + 2) => x.val) hj
  have := j.isLt
  omega

/-- Select the suffix's start state using the actual cap result. -/
def bussCappedResume (F C : ℕ) {T d : ℕ} (G : BussRoutine 1 T d)
    (start : Option Bool → Fin 3 → Bool → Fin d) (candidate : Option Bool)
    (s : Fin (bussRulerAddress F C).control) : Fin d :=
  match bussRulerAddressFlags F C s with
  | some (rem, overflow) => start candidate rem overflow
  | none => G.start candidate

/-- The suffix receives the frozen prefix's quotient tapes and the
finite remainder and overflow flags. -/
def bussCappedSymbolEntry (F C : ℕ) {T d : ℕ} (hT : 5 ≤ T + 2)
    (G : BussRoutine 1 T d) (start : Option Bool → Fin 3 → Bool → Fin d)
    (candidate : Option Bool) (address quotient : List Bool)
    (e mirror : ℕ) (rem : Fin 3) (overflow : Bool) : HolzerLogtimeConfig G.toMachine :=
  let z := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
  ⟨start candidate rem overflow, z.head, z.cells⟩

private theorem bussCappedResume_entry (F C : ℕ) {T d : ℕ} (hT : 5 ≤ T + 2)
    (G : BussRoutine 1 T d) (start : Option Bool → Fin 3 → Bool → Fin d)
    (candidate : Option Bool) (address quotient : List Bool)
    (e mirror : ℕ) (rem : Fin 3) (overflow : Bool) :
    bussControlRestart G (bussCappedResume F C G start) candidate
        (bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow) =
      bussCappedSymbolEntry F C hT G start candidate address quotient e mirror rem overflow := by
  have hflags := bussRulerAddressExit_flags F C candidate address quotient e mirror rem overflow
  let z := bussCappedPrefixExit F C hT candidate address quotient e mirror rem overflow
  have hc : bussCappedResume F C G start candidate z.state = start candidate rem overflow := by
    unfold bussCappedResume
    change (match bussRulerAddressFlags F C
        (bussRulerAddressExit F C candidate address quotient e mirror rem overflow).state with
      | some (r, o) => start candidate r o
      | none => G.start candidate) = _
    rw [hflags]
  exact congrArg (fun s => (⟨s, z.head, z.cells⟩ : HolzerLogtimeConfig G.toMachine)) hc

/-- A symbol suffix with a logarithmic bound after the fixed capped
prefix gives a canonical-address Buss reduction. The suffix tests the
quotient and remainder on a complete address and blank on overflow. -/
theorem bussCanonicalReduction_of_suffix (f : List Bool → List Bool) (C p : ℕ)
    (hC : 0 < C) (hpoly : ∀ w, (f w).length ≤ C * (w.length + 1) ^ p)
    {T d : ℕ} (hT : 5 ≤ T + 2) (G : BussRoutine 1 T d)
    (start : Option Bool → Fin 3 → Bool → Fin d) (K : ℕ)
    (hTail : ∀ (w address used rest : List Bool) (candidate : Option Bool) (mirror sweep : ℕ),
      let e := bussRulerExponent w.length
      let budget := (p + 1) * e + (C + p)
      let clock := e + 2 + 1 + sweep
      let out := bussDivideThreeDigits used
      used ++ rest = address → used.length = min address.length budget →
      ∃ steps z, steps ≤ K * (Nat.log 2 (w.length + 2) + 1) ∧
        bussContinue G.toMachine w (clock + 1)
          (some (bussCappedSymbolEntry p (C + p) hT G start candidate
            address out.1 e mirror out.2 (decide (rest ≠ [])))) steps = some z ∧
        holzerLogtimeAction G.toMachine w (clock + 1 + steps) z = none ∧
        (G.accept z.state = true ↔
          (if rest = [] then (f w)[3 * bussBinaryValue out.1 + out.2.val]? else none) = candidate)) :
    HolzerCanonicalDLogtimeReduction f := by
  let F := bussCappedPrefix p (C + p) hT
  let send := bussCappedResume p (C + p) G start
  let B := 2 * (p + 1) + (C + p) + 6
  refine ⟨bussControlCompose F G send, C, p, B + K + 1, hC, by omega, hpoly, ?_⟩
  intro w address candidate hcanonical
  let e := bussRulerExponent w.length
  let budget := (p + 1) * e + (C + p)
  obtain ⟨used, rest, mirror, sweep, hsplit, hlen, hrest, _, htime, hrun, hblock, _, _, _, hd, hm⟩ :=
    bussRulerAddress_run p (C + p) w address candidate
  let first := e + 2 + 1 + sweep
  let out := bussDivideThreeDigits used
  let finalPrefix := bussRulerAddressExit p (C + p) candidate address out.1 e mirror
    out.2 (decide (rest ≠ []))
  let z := bussCappedPrefixExit p (C + p) hT candidate address out.1 e mirror
    out.2 (decide (rest ≠ []))
  have hzrun : holzerLogtimeRun F.toMachine w address candidate first = some z := by
    have hone : bussPrefixEmbedding hT 1 = 1 := by
      apply Fin.ext
      change 1 = 1 % (T + 2)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    have h := bussTapeEmbed_run (bussRulerRoutine p (C + p)) (bussPrefixEmbedding hT)
      rfl hone w address candidate first
    change holzerLogtimeRun F.toMachine w address candidate first =
      (holzerLogtimeRun (bussRulerAddress p (C + p)) w address candidate first).map _ at h
    rw [hrun] at h
    exact h
  have hzblock : holzerLogtimeAction F.toMachine w first z = none :=
    (bussTapeEmbed_blocked (bussRulerRoutine p (C + p)) (bussPrefixEmbedding hT) rfl
      w first finalPrefix (fun _ => 0) (fun _ _ => none)).mpr hblock
  obtain ⟨second, v, hsecondTime, hsecond, hvblock, hv⟩ :=
    hTail w address used rest candidate mirror sweep hsplit hlen
  have hentry := bussCappedResume_entry p (C + p) hT G start candidate address
    out.1 e mirror out.2 (decide (rest ≠ []))
  rw [← hentry] at hsecond
  let last := bussControlComposeRight F G send candidate v
  have hlog : Nat.log 2 (w.length + 2) ≤ Nat.log 2 (w.length + address.length + 2) :=
    Nat.log_mono_right (by omega)
  have hbound : first + 1 + second ≤ (B + K + 1) *
      (Nat.log 2 (w.length + address.length + 2) + 1) := by
    have htotal : first + 1 + second ≤ (B + K + 1) * (Nat.log 2 (w.length + 2) + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
      change first ≤ B * (Nat.log 2 (w.length + 2) + 1) at htime
      change second ≤ K * (Nat.log 2 (w.length + 2) + 1) at hsecondTime
      omega
    exact htotal.trans (Nat.mul_le_mul_left _ (by omega))
  refine ⟨first + 1 + second, last, hbound,
    bussControlCompose_run F G send w address candidate first second z v hzrun hzblock hsecond,
    bussControlComposeRight_blocked F G send w candidate (first + 1 + second) v hvblock, ?_⟩
  rw [bussControlComposeRight_accept]
  rw [hv]
  by_cases hr : rest = []
  · have he : used = address := by simpa only [hr, List.append_nil] using hsplit
    have hvalue : 3 * bussBinaryValue out.1 + out.2.val = bussBinaryValue used := by
      change bussBinaryValue out.1 = bussBinaryValue used / 3 at hd
      change out.2.val = bussBinaryValue used % 3 at hm
      rw [hd, hm, Nat.div_add_mod]
    rw [ite_eq_left hr, hvalue, he]
    rfl
  · have hm : budget < address.length := hrest.mp hr
    have hcapacity : (f w).length ≤ 2 ^ budget :=
      (hpoly w).trans (bussRulerPolynomialBound w.length C p)
    have hblank := canonical_lookup_past_cutoff hcanonical (by dsimp [budget]; omega) hcapacity hm
    rw [ite_eq_right hr, hblank]


end

end Agafonov.Closing.Holzer2
