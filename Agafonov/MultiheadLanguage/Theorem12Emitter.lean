import Agafonov.MultiheadLanguage.Theorem12Counters
import Agafonov.MultiheadLanguage.Theorem12CertificateArithmetic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Finite affine emission with a length-scanning head

Ďuriš, Královič and Pardubská, JCSS 114 (2020), Theorem 12,
repaired Lemma 16 and E11.

A bounded representative of the scanned length retains a finite
initial segment and then cycles with the denominator as period.
Each wrap emits the nonnegative slope; the representative at the
right marker determines a bounded last batch. This replaces the
signed residual by an equivalent nonnegative command schedule.
-/

namespace Agafonov.MultiheadLanguage
namespace TwelveEmitter

noncomputable section

def base (E : TwelveAffine) : ℕ := E.intercept.natAbs + 1

def width (E : TwelveAffine) : ℕ := base E + E.denominator

abbrev Rep (E : TwelveAffine) := Fin (width E)

def repZero (E : TwelveAffine) : Rep E :=
  ⟨0, by unfold width base; omega⟩

def repTick (E : TwelveAffine) (r : Rep E) : Rep E :=
  if h : r.val + 1 < width E then ⟨r.val + 1, h⟩
  else ⟨base E, by
    unfold width
    have hd := E.denominator_pos
    omega⟩

def wrap (E : TwelveAffine) (r : Rep E) : ℕ :=
  if r.val + 1 < width E then 0 else 1

def representative (E : TwelveAffine) : ℕ → Rep E
  | 0 => repZero E
  | n + 1 => repTick E (representative E n)

def wraps (E : TwelveAffine) : ℕ → ℕ
  | 0 => 0
  | n + 1 => wraps E n + wrap E (representative E n)

/-- The finite representative and the number of completed periods
partition the scanned length exactly. -/
theorem representative_length (E : TwelveAffine) (n : ℕ) :
    n = (representative E n).val + E.denominator * wraps E n := by
  induction n with
  | zero => simp [representative, repZero, wraps]
  | succ n ih =>
      let r := representative E n
      change n + 1 = (repTick E r).val +
        E.denominator * (wraps E n + wrap E r)
      have ih' : n = r.val + E.denominator * wraps E n := ih
      by_cases h : r.val + 1 < width E
      · have ht : (repTick E r).val = r.val + 1 := by
          simp [repTick, h]
        have hw : wrap E r = 0 := if_pos h
        have hsum : wraps E n + wrap E r = wraps E n :=
          (congrArg (fun t : ℕ => wraps E n + t) hw).trans (Nat.add_zero _)
        calc
          n + 1 = (r.val + E.denominator * wraps E n) + 1 :=
            congrArg (fun t : ℕ => t + 1) ih'
          _ = (r.val + 1) + E.denominator * wraps E n :=
            Nat.add_right_comm _ _ _
          _ = (repTick E r).val + E.denominator * wraps E n :=
            congrArg (fun t : ℕ => t + E.denominator * wraps E n) ht.symm
          _ = (repTick E r).val +
              E.denominator * (wraps E n + wrap E r) :=
            congrArg (fun t : ℕ => (repTick E r).val + E.denominator * t) hsum.symm
      · have hr := r.isLt
        have hend : r.val + 1 = base E + E.denominator := by
          change r.val < width E at hr
          unfold width at h hr
          omega
        have ht : (repTick E r).val = base E := by
          simp [repTick, h]
        have hw : wrap E r = 1 := if_neg h
        rw [ht, hw, Nat.mul_add, Nat.mul_one]
        omega

/-- Once any period has wrapped, the representative is beyond the
absolute intercept. -/
theorem representative_large (E : TwelveAffine) (n : ℕ) :
    0 < wraps E n → base E ≤ (representative E n).val := by
  induction n with
  | zero => simp [wraps]
  | succ n ih =>
      let r := representative E n
      change 0 < wraps E n + wrap E r → base E ≤ (repTick E r).val
      intro hw
      by_cases h : r.val + 1 < width E
      · have hw' : wrap E r = 0 := if_pos h
        have ht : (repTick E r).val = r.val + 1 := by
          simp [repTick, h]
        rw [hw', Nat.add_zero] at hw
        have hi : base E ≤ r.val := ih hw
        omega
      · have ht : (repTick E r).val = base E := by
          simp [repTick, h]
        rw [ht]

def emitted (E : TwelveAffine) (n : ℕ) : ℕ :=
  E.slope.toNat * wraps E n

def quantity (E : TwelveAffine) (r : Rep E) : ℕ :=
  E.slope.toNat * wrap E r

theorem emitted_succ (E : TwelveAffine) (n : ℕ) :
    emitted E (n + 1) = emitted E n + quantity E (representative E n) := by
  simp only [emitted, wraps, quantity, Nat.mul_add]

theorem emitted_mono (E : TwelveAffine) {i j : ℕ} (h : i ≤ j) :
    emitted E i ≤ emitted E j := by
  induction j with
  | zero =>
      have he : i = 0 := by omega
      subst i
      exact le_rfl
  | succ j ih =>
      by_cases hi : i ≤ j
      · have hh := ih hi
        rw [emitted_succ]
        omega
      · have he : i = j + 1 := by omega
        subst i
        exact le_rfl

/-- The emitted period batches and the bounded last batch total the
exact certified amount. Negative slopes cannot wrap on an admissible
length; zero slope is also allowed. -/
theorem emitted_exact (E : TwelveAffine) (n amount : ℕ)
    (he : E.exactAt n amount) :
    emitted E n + E.value (representative E n).val = amount := by
  let r := (representative E n).val
  let q := wraps E n
  have hlen : n = r + E.denominator * q := representative_length E n
  change E.slope.toNat * q + E.value r = amount
  by_cases hq : q = 0
  · have hnr : n = r := by
      simpa only [hq, Nat.mul_zero, Nat.add_zero] using hlen
    rw [hq, Nat.mul_zero, Nat.zero_add, ← hnr]
    exact TwelveCertificate.value_of_exact he
  · have hqpos : 0 < q := by omega
    have hlarge : E.intercept.natAbs + 1 ≤ r :=
      representative_large E n hqpos
    have hnr : r ≤ n := by omega
    have hrge : (E.intercept.natAbs : ℤ) + 1 ≤ (r : ℤ) := by omega
    have hnge : (r : ℤ) ≤ (n : ℤ) := by omega
    have hbhi : E.intercept ≤ (E.intercept.natAbs : ℤ) := Int.le_natAbs
    have hblo : -(E.intercept.natAbs : ℤ) ≤ E.intercept := by
      have H : -E.intercept ≤ ((-E.intercept).natAbs : ℤ) := Int.le_natAbs
      rw [Int.natAbs_neg] at H
      omega
    have hex : (E.denominator : ℤ) * (amount : ℤ) =
        E.slope * (n : ℤ) + E.intercept := he
    have hnon : 0 ≤ E.slope * (n : ℤ) + E.intercept := by
      rw [← hex]
      positivity
    have hs : 0 ≤ E.slope := by
      by_contra hneg
      have hle : E.slope ≤ -1 := by omega
      have hm : E.slope * (n : ℤ) ≤ -(n : ℤ) := by
        calc
          _ ≤ (-1 : ℤ) * (n : ℤ) :=
            mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg _)
          _ = _ := neg_one_mul _
      omega
    have hrnon : 0 ≤ E.slope * (r : ℤ) + E.intercept := by
      by_cases hz : E.slope = 0
      · rw [hz, zero_mul, zero_add] at hnon ⊢
        exact hnon
      · have hle : (1 : ℤ) ≤ E.slope := by omega
        have hm : (r : ℤ) ≤ E.slope * (r : ℤ) := by
          calc
            _ = 1 * (r : ℤ) := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right hle (Int.natCast_nonneg _)
        omega
    have hcast : (n : ℤ) = (r : ℤ) + (E.denominator : ℤ) * (q : ℤ) := by
      exact_mod_cast hlen
    have hcalc : (E.denominator : ℤ) *
        ((amount : ℤ) - E.slope * (q : ℤ)) =
          E.slope * (r : ℤ) + E.intercept := by
      rw [hcast] at hex
      linear_combination hex
    have hden : (0 : ℤ) < (E.denominator : ℤ) := by
      exact_mod_cast E.denominator_pos
    have hdiff : 0 ≤ (amount : ℤ) - E.slope * (q : ℤ) := by
      by_contra hn
      have hm := mul_neg_of_pos_of_neg hden
        (show (amount : ℤ) - E.slope * (q : ℤ) < 0 by omega)
      omega
    have hc : E.slope.toNat * q ≤ amount := by
      have H : ((E.slope.toNat * q : ℕ) : ℤ) ≤ (amount : ℤ) := by
        rw [Nat.cast_mul, Int.toNat_of_nonneg hs]
        omega
      exact_mod_cast H
    have he' : E.exactAt r (amount - E.slope.toNat * q) := by
      change (E.denominator : ℤ) * ((amount - E.slope.toNat * q : ℕ) : ℤ) =
        E.slope * (r : ℤ) + E.intercept
      rw [Nat.cast_sub hc, Nat.cast_mul, Int.toNat_of_nonneg hs]
      exact hcalc
    rw [TwelveCertificate.value_of_exact he']
    omega

def batchBound (E : TwelveAffine) : ℕ :=
  E.slope.toNat + (Finset.univ : Finset (Rep E)).sup (fun r => E.value r.val)

theorem quantity_le_bound (E : TwelveAffine) (r : Rep E) :
    quantity E r ≤ batchBound E := by
  unfold quantity wrap batchBound
  split
  · rw [Nat.mul_zero]
    exact Nat.zero_le _
  · rw [Nat.mul_one]
    omega

theorem representative_value_le_bound (E : TwelveAffine) (r : Rep E) :
    E.value r.val ≤ batchBound E := by
  have h : E.value r.val ≤
      (Finset.univ : Finset (Rep E)).sup (fun s => E.value s.val) :=
    Finset.le_sup (s := (Finset.univ : Finset (Rep E)))
      (f := fun s : Rep E => E.value s.val) (Finset.mem_univ r)
  unfold batchBound
  omega

def pack (E : TwelveAffine) (k : ℕ) : Fin (batchBound E + 1) :=
  ⟨min k (batchBound E), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem pack_val (E : TwelveAffine) (k : ℕ) (hk : k ≤ batchBound E) :
    (pack E k).val = k :=
  Nat.min_eq_left hk

/-- A unit operation has finite control. Its entry and preparation
functions use no tape length. The operation itself sees only the
letter under the working head. -/
structure Target (S : Type) where
  prepare : S → TwoWaySymbol Unit → S
  beginUnit : S → S
  tick : S → TwoWaySymbol Unit → Option (S × TwoWayDir)

/-- The abstract unit-operation relation includes both coordinate bounds. -/
def UnitStep {S : Type} (U : Target S) (n : ℕ) (a b : S × ℕ) : Prop :=
  a.2 ≤ n + 1 ∧ b.2 ≤ n + 1 ∧
    ∃ m, U.tick a.1 (twoWayLetter (List.replicate n ()) a.2) = some (b.1,m) ∧
      TwoWayMoveAt m a.2 b.2

/-- The finite scan control and bounded pending command count. -/
inductive Phase (E : TwelveAffine)
  | launch
  | scan (r : Rep E)
  | batch (r : Rep E) (ending : Bool) (k : Fin (batchBound E + 1))
  | command (r : Rep E) (ending : Bool) (k : Fin (batchBound E + 1))
  | rewind
  | done
  deriving DecidableEq, Fintype

abbrev State (E : TwelveAffine) (S : Type) := Phase E × S

def workIndex (swap : Bool) : Fin 2 := if swap then 1 else 0
def scanIndex (swap : Bool) : Fin 2 := if swap then 0 else 1

def coordinates (swap : Bool) (p x : ℕ) : Fin 2 → ℕ :=
  if swap then ![x,p] else ![p,x]

def directions (swap : Bool) (m d : TwoWayDir) : Fin 2 → TwoWayDir :=
  if swap then ![d,m] else ![m,d]

theorem coordinates_work (swap : Bool) (p x : ℕ) :
    coordinates swap p x (workIndex swap) = p := by
  cases swap <;> rfl

theorem coordinates_scan (swap : Bool) (p x : ℕ) :
    coordinates swap p x (scanIndex swap) = x := by
  cases swap <;> rfl

def resume (E : TwelveAffine) (r : Rep E) (ending : Bool) : Phase E :=
  if ending then .rewind else .scan r

def tick {S : Type} (E : TwelveAffine) (U : Target S)
    (s : State E S) (v w : TwoWaySymbol Unit) :
    Option (State E S × (TwoWayDir × TwoWayDir)) :=
  match s.1 with
  | .launch =>
      some ((.scan (repZero E), U.prepare s.2 v), .stay, .right)
  | .scan r =>
      if w = .right then
        some ((.batch r true (pack E (E.value r.val)), s.2), .stay, .stay)
      else
        some ((.batch (repTick E r) false (pack E (quantity E r)), s.2), .stay, .right)
  | .batch r ending k =>
      if k.val = 0 then some ((resume E r ending, s.2), .stay, .stay)
      else some ((.command r ending (pack E (k.val - 1)), U.beginUnit s.2), .stay, .stay)
  | .command r ending k =>
      match U.tick s.2 v with
      | some (t,m) => some ((.command r ending k,t),m,.stay)
      | none => some ((.batch r ending k,s.2),.stay,.stay)
  | .rewind =>
      if w = .left then some ((.done,s.2),.stay,.stay)
      else some ((.rewind,s.2),.stay,.left)
  | .done => none

def vectorTick {S : Type} (E : TwelveAffine) (U : Target S) (swap : Bool)
    (s : State E S) (v : Fin 2 → TwoWaySymbol Unit) :
    Option (State E S × (Fin 2 → TwoWayDir)) :=
  (tick E U s (v (workIndex swap)) (v (scanIndex swap))).map
    (fun a => (a.1, directions swap a.2.1 a.2.2))

def accept {E : TwelveAffine} {S : Type} (s : State E S) : Bool :=
  match s.1 with
  | .done => true
  | _ => false

def machine {S : Type} [Fintype S] (E : TwelveAffine) (U : Target S)
    (swap : Bool) (s : S) : TwoWayMachine Unit 2 (Fintype.card (State E S)) :=
  twelveRoutineMachine (Phase.launch,s) accept (vectorTick E U swap)

def config {S : Type} [Fintype S] {E : TwelveAffine} (swap : Bool)
    (s : State E S) (p x : ℕ) : Config 2 (Fintype.card (State E S)) :=
  twelveRoutineConfig s (coordinates swap p x)

abbrev Reach {S : Type} [Fintype S] (E : TwelveAffine) (U : Target S)
    (swap : Bool) (s : S) (n : ℕ) (a : State E S) (p x : ℕ)
    (b : State E S) (q y : ℕ) : Prop :=
  Relation.ReflTransGen (TwoWayStep false (machine E U swap s) (List.replicate n ()))
    (config swap a p x) (config swap b q y)

section Driver

variable {S : Type} [Fintype S]
variable (E : TwelveAffine) (U : Target S) (swap : Bool) (s : S) (n : ℕ)

private theorem driver_step (a b : State E S) (p x q y : ℕ) (m d : TwoWayDir)
    (hp : p ≤ n+1) (hx : x ≤ n+1) (hq : q ≤ n+1) (hy : y ≤ n+1)
    (ht : tick E U a (twoWayLetter (List.replicate n ()) p)
      (twoWayLetter (List.replicate n ()) x) = some (b,m,d))
    (hm : TwoWayMoveAt m p q) (hd : TwoWayMoveAt d x y) :
    TwoWayStep false (machine E U swap s) (List.replicate n ())
      (config swap a p x) (config swap b q y) := by
  apply twelveRoutineMachine_step (k := 2) (Phase.launch,s) accept
    (vectorTick E U swap) n a b
    (coordinates swap p x) (coordinates swap q y) (directions swap m d)
  · intro i
    cases swap <;> fin_cases i <;> first | exact hp | exact hx
  · intro i
    cases swap <;> fin_cases i <;> first | exact hq | exact hy
  · change (tick E U a
      (twoWayLetter (List.replicate n ()) (coordinates swap p x (workIndex swap)))
      (twoWayLetter (List.replicate n ()) (coordinates swap p x (scanIndex swap)))).map
        (fun z => (z.1,directions swap z.2.1 z.2.2)) =
          some (b,directions swap m d)
    rw [coordinates_work, coordinates_scan, ht]
    rfl
  · intro i
    cases swap <;> fin_cases i <;> first | exact hm | exact hd

private theorem lift_unit (r : Rep E) (ending : Bool) (k : Fin (batchBound E + 1))
    (x : ℕ) (hx : x ≤ n+1) {a b : S × ℕ}
    (h : Relation.ReflTransGen (UnitStep U n) a b) :
    Reach E U swap s n (.command r ending k,a.1) a.2 x
      (.command r ending k,b.1) b.2 x := by
  apply Relation.ReflTransGen.lift
    (fun z : S × ℕ => config swap (Phase.command r ending k,z.1) z.2 x) _ h
  intro c e he
  rcases he with ⟨hc,he,m,ht,hm⟩
  exact driver_step E U swap s n _ _ _ _ _ _ m .stay hc hx he hx
    (by simp only [tick, ht]) hm rfl

variable (amount : ℕ) (Inv : ℕ → S → ℕ → Prop)
variable (unit : ∀ j < amount, ∀ a p, Inv j a p → p ≤ n+1 →
  ∃ b q, Inv (j+1) b q ∧ q ≤ n+1 ∧
    Relation.ReflTransGen (UnitStep U n) (U.beginUnit a,p) (b,q) ∧
    U.tick b (twoWayLetter (List.replicate n ()) q) = none)

include unit in
private theorem run_batch (r : Rep E) (ending : Bool) (x : ℕ) (hx : x ≤ n+1) :
    ∀ k, k ≤ batchBound E → ∀ j a p, j+k ≤ amount → Inv j a p → p ≤ n+1 →
      ∃ b q, Inv (j+k) b q ∧ q ≤ n+1 ∧
        Reach E U swap s n (.batch r ending (pack E k),a) p x
          (resume E r ending,b) q x := by
  intro k
  induction k with
  | zero =>
      intro hk j a p _hj ha hp
      have hs := driver_step E U swap s n
        (Phase.batch r ending (pack E 0),a) (resume E r ending,a)
        p x p x .stay .stay hp hx hp hx (by
          simp [tick, pack_val E 0 hk]) rfl rfl
      exact ⟨a,p,ha,hp,Relation.ReflTransGen.single hs⟩
  | succ k ih =>
      intro hk j a p hj ha hp
      have hkle : k ≤ batchBound E := by omega
      have hjlt : j < amount := by omega
      obtain ⟨b,q,hb,hq,hunit,hstop⟩ := unit j hjlt a p ha hp
      have hs := driver_step E U swap s n
        (Phase.batch r ending (pack E (k+1)),a)
        (Phase.command r ending (pack E k),U.beginUnit a)
        p x p x .stay .stay hp hx hp hx (by
          simp [tick, pack_val E (k+1) hk]) rfl rfl
      have hm := lift_unit E U swap s n r ending (pack E k) x hx hunit
      have ht := driver_step E U swap s n
        (Phase.command r ending (pack E k),b) (Phase.batch r ending (pack E k),b)
        q x q x .stay .stay hq hx hq hx (by simp only [tick, hstop]) rfl rfl
      obtain ⟨c,u,hc,hu,hr⟩ := ih hkle (j+1) b q (by omega) hb hq
      have he : j+1+k = j+(k+1) := by omega
      rw [he] at hc
      exact ⟨c,u,hc,hu,((Relation.ReflTransGen.head hs hm).tail ht).trans hr⟩

include unit in
private theorem run_scan (a : S) (p : ℕ) (hp : p ≤ n+1)
    (hi : Inv 0 (U.prepare a (twoWayLetter (List.replicate n ()) p)) p)
    (hcount : emitted E n ≤ amount) :
    ∀ l, l ≤ n → ∃ v q, Inv (emitted E l) v q ∧ q ≤ n+1 ∧
      Reach E U swap s n (.launch,a) p 0 (.scan (representative E l),v) q (l+1) := by
  intro l
  induction l with
  | zero =>
      intro _hl
      have hs := driver_step E U swap s n (Phase.launch,a)
        (Phase.scan (repZero E),U.prepare a (twoWayLetter (List.replicate n ()) p))
        p 0 p 1 .stay .right hp (Nat.zero_le _) hp (by omega) rfl rfl rfl
      refine ⟨_,p,?_,hp,Relation.ReflTransGen.single hs⟩
      simpa only [emitted, wraps, Nat.mul_zero] using hi
  | succ l ih =>
      intro hl
      obtain ⟨v,q,ha,hq,hr⟩ := ih (by omega)
      let r := representative E l
      have hx : l+1 ≤ n+1 := by omega
      have hy : l+1+1 ≤ n+1 := by omega
      have hn : twoWayLetter (List.replicate n ()) (l+1) ≠ .right :=
        fun h => by
          have he := (twelveUnaryLetter_right_iff n (l+1) hx).1 h
          omega
      have hs := driver_step E U swap s n
        (Phase.scan r,v) (Phase.batch (repTick E r) false (pack E (quantity E r)),v)
        q (l+1) q (l+1+1) .stay .right hq hx hq hy (by
          simp [tick, hn]) rfl rfl
      have htotal : emitted E l + quantity E r ≤ amount := by
        change emitted E l + quantity E (representative E l) ≤ amount
        rw [← emitted_succ]
        exact (emitted_mono E hl).trans hcount
      obtain ⟨b,u,hb,hu,hbReach⟩ :=
        run_batch E U swap s n amount Inv unit (repTick E r) false (l+1+1) hy
          (quantity E r) (quantity_le_bound E r) (emitted E l) v q htotal ha hq
      have hb' : Inv (emitted E (l+1)) b u := by
        rw [emitted_succ]
        exact hb
      exact ⟨b,u,hb',hu,(hr.tail hs).trans hbReach⟩

private theorem run_rewind (a : S) (p : ℕ) (hp : p ≤ n+1)
    (x : ℕ) (hx : x ≤ n+1) :
    Reach E U swap s n (.rewind,a) p x (.done,a) p 0 := by
  induction x with
  | zero =>
      exact Relation.ReflTransGen.single
        (driver_step E U swap s n (Phase.rewind,a) (Phase.done,a)
          p 0 p 0 .stay .stay hp hx hp hx rfl rfl rfl)
  | succ x ih =>
      have hx' : x ≤ n+1 := by omega
      have hn : twoWayLetter (List.replicate n ()) (x+1) ≠ .left :=
        fun he => by
          have H := (twelveUnaryLetter_left_iff n (x+1)).1 he
          omega
      have hs := driver_step E U swap s n (Phase.rewind,a) (Phase.rewind,a)
        p (x+1) p x .stay .left hp hx hp hx' (by simp [tick, hn]) rfl rfl
      exact Relation.ReflTransGen.head hs (ih hx')

include unit in
/-- Given the one-command correctness relation, the finite emitter
runs exactly the certified number of commands and returns the scanning
head to zero. The invariant may depend on the initial working value. -/
theorem run (a : S) (p : ℕ) (hp : p ≤ n+1) (he : E.exactAt n amount)
    (hi : Inv 0 (U.prepare a (twoWayLetter (List.replicate n ()) p)) p) :
    ∃ b q, Inv amount b q ∧ q ≤ n+1 ∧
      TwelveRoutineHalts (machine E U swap s) n
        (config swap (Phase.launch,a) p 0) (config swap (Phase.done,b) q 0) := by
  have ht := emitted_exact E n amount he
  have hc : emitted E n ≤ amount := by omega
  obtain ⟨v,q,hv,hq,hr⟩ := run_scan E U swap s n amount Inv unit a p hp hi hc n le_rfl
  let r := representative E n
  have hmarker : twoWayLetter (List.replicate n ()) (n+1) = .right :=
    (twelveUnaryLetter_right_iff n (n+1) le_rfl).2 rfl
  have hs := driver_step E U swap s n (Phase.scan r,v)
    (Phase.batch r true (pack E (E.value r.val)),v)
    q (n+1) q (n+1) .stay .stay hq le_rfl hq le_rfl (by simp [tick, hmarker]) rfl rfl
  have htotal : emitted E n + E.value r.val = amount := ht
  obtain ⟨b,u,hb,hu,hbReach⟩ :=
    run_batch E U swap s n amount Inv unit r true (n+1) le_rfl (E.value r.val)
      (representative_value_le_bound E r) (emitted E n) v q htotal.le hv hq
  have hrew := run_rewind E U swap s n b u hu (n+1) le_rfl
  rw [htotal] at hb
  refine ⟨b,u,hb,hu,((hr.tail hs).trans hbReach).trans hrew,?_,?_⟩
  · exact twelveRoutineMachine_terminal (k := 2) (Phase.launch,s) accept
      (vectorTick E U swap) n (Phase.done,b) (coordinates swap u 0) (fun _ => rfl)
  · change accept ((Fintype.equivFin (State E S)).symm
      (Fintype.equivFin (State E S) (Phase.done,b))) = true
    simp only [Equiv.symm_apply_apply, accept]

end Driver

/-- A single probe command advances its working head once. -/
def probeTarget : Target Bool where
  prepare := fun b _ => b
  beginUnit := fun _ => false
  tick := fun b _ => if b then none else some (true,.right)

end
end TwelveEmitter

open TwelveEmitter in
/-- Lemma 16: an exact nonnegative affine displacement can be
performed by a two-head marker-only routine whenever there is room. -/
theorem twelveAffineProbe_holds (E : TwelveAffine) :
    ∃ (q : ℕ) (A : TwoWayMachine Unit 2 q), TwelveProbeCorrect A E := by
  refine ⟨Fintype.card (State E Bool), machine E probeTarget true false, ?_, ?_⟩
  · exact twelveRoutineMachine_det (k := 2) (Phase.launch,false) accept
      (vectorTick E probeTarget true)
  · intro n amount p he hroom
    let Inv : ℕ → Bool → ℕ → Prop := fun j _ q => q = p+j
    have hunit : ∀ j < amount, ∀ a q, Inv j a q → q ≤ n+1 →
        ∃ b u, Inv (j+1) b u ∧ u ≤ n+1 ∧
          Relation.ReflTransGen (UnitStep probeTarget n) (probeTarget.beginUnit a,q) (b,u) ∧
          probeTarget.tick b (twoWayLetter (List.replicate n ()) u) = none := by
      intro j hj a q hq hbound
      change q = p+j at hq
      have hu : q+1 ≤ n+1 := by omega
      refine ⟨true,q+1,?_,hu,Relation.ReflTransGen.single ?_,rfl⟩
      · change q+1 = p+(j+1)
        omega
      · exact ⟨hbound,hu,TwoWayDir.right,rfl,rfl⟩
    have hp : p ≤ n+1 := by omega
    have hi : Inv 0 (probeTarget.prepare false (twoWayLetter (List.replicate n ()) p)) p := rfl
    obtain ⟨b,q,hq,_hb,hr⟩ := run E probeTarget true false n amount Inv hunit false p hp he hi
    have hentry : (fun i : Fin 2 => if i = 0 then 0 else p) = coordinates true p 0 := by
      funext i
      fin_cases i <;> rfl
    refine ⟨config true (Phase.done,b) q 0,?_,rfl,?_⟩
    · rw [hentry]
      exact hr
    · change q = p+amount
      exact hq

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.representative_length
#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.representative_large
#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.emitted_succ
#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.emitted_mono
#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.emitted_exact
#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.quantity_le_bound
#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.representative_value_le_bound
#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.pack_val
#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.coordinates_work
#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.coordinates_scan
#print axioms Agafonov.MultiheadLanguage.TwelveEmitter.run
#print axioms Agafonov.MultiheadLanguage.twelveAffineProbe_holds
