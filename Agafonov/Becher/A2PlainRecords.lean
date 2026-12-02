import Agafonov.Becher.A2Infimum
import Agafonov.Becher.Bch54RecordInjection

/-!
# Records along unary runs

Becher and Heiber, Normal numbers and finite automata, TCS 477 (2013),
Section 2.2, Definition 5, compatibility D8. Equal-length blocks in an
accepting run of an injective partial transducer are distinguished by
their entry state, exit state and output. Arbitrary completion is used
only to measure the accepted run, not as a lossless compiler.
-/

namespace Agafonov.Becher.A2

open Filter
open scoped ENNReal BigOperators

/-- D8: a total table agreeing with the unary machine on every enabled
transition. No losslessness is asserted for the completion. -/
def plainCompletion {a : ℕ} (M : Transducer a 1) :
    SequentialTable a a 1 M.size where
  start := M.start
  step p c :=
    let z := (unaryStep M p c).getD (M.start, [])
    (z.1, fun _ => z.2)

private theorem plain_unary_append {a : ℕ} (M : Transducer a 1)
    (p : Fin M.size) (u v : List (Fin a)) :
    unaryRunFrom M p (u ++ v) =
      (unaryRunFrom M p u).bind (fun r =>
        (unaryRunFrom M r.1 v).map (fun s => (s.1, r.2 ++ s.2))) := by
  induction u generalizing p with
  | nil =>
      change unaryRunFrom M p v =
        (unaryRunFrom M p v).map (fun s => (s.1, [] ++ s.2))
      cases unaryRunFrom M p v <;> rfl
  | cons c u ih =>
      simp only [List.cons_append, unaryRunFrom]
      cases h : unaryStep M p c with
      | none => rfl
      | some z =>
          simp only [Option.bind_some]
          rw [ih]
          cases unaryRunFrom M z.1 u with
          | none => rfl
          | some r =>
              change
                ((unaryRunFrom M r.1 v).map
                  (fun s => (s.1, r.2 ++ s.2))).map
                    (fun s => (s.1, z.2 ++ s.2)) =
                (unaryRunFrom M r.1 v).map
                  (fun s => (s.1, (z.2 ++ r.2) ++ s.2))
              cases unaryRunFrom M r.1 v with
              | none => rfl
              | some s =>
                  change some (s.1, z.2 ++ (r.2 ++ s.2)) =
                    some (s.1, (z.2 ++ r.2) ++ s.2)
                  rw [List.append_assoc]

private theorem plain_completion_run {a : ℕ} (M : Transducer a 1)
    (p : Fin M.size) (u : List (Fin a))
    (z : Fin M.size × List (Fin a))
    (h : unaryRunFrom M p u = some z) :
    (plainCompletion M).runFrom p u = (z.1, fun _ => z.2) := by
  induction u generalizing p z with
  | nil =>
      have he : (p, ([] : List (Fin a))) = z := Option.some.inj h
      subst z
      rfl
  | cons c u ih =>
      cases hs : unaryStep M p c with
      | none => simp [unaryRunFrom, hs] at h
      | some v =>
          cases ht : unaryRunFrom M v.1 u with
          | none => simp [unaryRunFrom, hs, ht] at h
          | some w =>
              have hz : (w.1, v.2 ++ w.2) = z := by
                simpa [unaryRunFrom, hs, ht] using h
              subst z
              have hstep : (plainCompletion M).step p c =
                  (v.1, fun _ => v.2) := by
                simp [plainCompletion, hs]
              rw [SequentialTable.runFrom, hstep, ih v.1 w ht]

private def plainConfig {a : ℕ} (M : Transducer a 1)
    (x : ℕ → Fin a) (h : M.Accepts (input1 x)) (t : ℕ) : Config M :=
  (M.config (input1 x) t).get (h.1 t)

private theorem plain_config_eq {a : ℕ} (M : Transducer a 1)
    (x : ℕ → Fin a) (h : M.Accepts (input1 x)) (t : ℕ) :
    M.config (input1 x) t = some (plainConfig M x h t) :=
  Option.eq_some_of_isSome (h.1 t)

private theorem plain_prefix_record {a : ℕ} (ha : 2 ≤ a) (M : Transducer a 1)
    (x : ℕ → Fin a) (h : M.Accepts (input1 x)) (t : ℕ) :
    (plainCompletion M).record (prefixList x t) =
      ((plainConfig M x h t).state, fun _ => (plainConfig M x h t).out) := by
  have hr := (unaryRunCorrespondenceStatement_holds a ha M x t
    (plainConfig M x h t)).mp (plain_config_eq M x h t)
  exact plain_completion_run M M.start (prefixList x t) _ hr.1

private theorem plain_prefix_success {a : ℕ} (ha : 2 ≤ a) (M : Transducer a 1)
    (x : ℕ → Fin a) (h : M.Accepts (input1 x)) (t : ℕ) :
    unaryRunFrom M M.start (prefixList x t) =
      some ((plainCompletion M).endState (prefixList x t),
        (plainCompletion M).output (prefixList x t) 0) := by
  have hr := (unaryRunCorrespondenceStatement_holds a ha M x t
    (plainConfig M x h t)).mp (plain_config_eq M x h t)
  simpa only [SequentialTable.endState, SequentialTable.output,
    plain_prefix_record ha M x h t] using hr.1

private theorem plain_information_self {a : ℕ} (ha : 2 ≤ a) :
    informationUnit a a = 1 := by
  unfold informationUnit
  apply Real.logb_self_eq_one
  exact_mod_cast (show 1 < a by omega)

/-- D8: completion preserves the rate on the specified accepting input. -/
theorem plain_completion_rate {a : ℕ} (ha : 2 ≤ a) (M : Transducer a 1)
    (x : ℕ → Fin a) (h : M.Accepts (input1 x)) :
    (plainCompletion M).streamRate ha ha x =
      M.ratio Nat.one_pos (input1 x) := by
  unfold SequentialTable.streamRate Transducer.ratio
  apply liminf_congr
  apply Eventually.of_forall
  intro t
  rw [plain_config_eq M x h t]
  have hp := ((unaryRunCorrespondenceStatement_holds a ha M x t
    (plainConfig M x h t)).mp (plain_config_eq M x h t)).2 0
  rw [SequentialTable.prefixRatio, SequentialTable.totalLength, Fin.sum_univ_one,
    SequentialTable.output, plain_prefix_record ha M x h t, plain_information_self ha,
    ENNReal.ofReal_one, mul_one]
  change (if t = 0 then 0 else
    ((plainConfig M x h t).out.length : ℝ≥0∞)/(t : ℝ≥0∞)) =
    (if (plainConfig M x h t).pos 0 = 0 then 0 else
      ((plainConfig M x h t).out.length : ℝ≥0∞)/
        ((plainConfig M x h t).pos 0 : ℝ≥0∞))
  rw [hp]

/-- D8: the complete finite record of a block on a given run, with
entry and exit states and the local output, not the accumulated output. -/
def plainBlockRecord {a b q : ℕ} (C : SequentialTable a b 1 q)
    (x : ℕ → Fin a) (r j : ℕ) : Fin q × (Fin q × List (Fin b)) :=
  let p := C.endState (prefixList x (j*r))
  let z := C.runFrom p (List.ofFn (blockAt r x j))
  (p,z.1,z.2 0)

/-- D8: finite losslessness implies injectivity of the witnessed
fixed-length local records, by the reachable-state cancellation lemma. -/
theorem plain_lossless_collision {a b q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (C : SequentialTable a b 1 q) (hC : C.FiniteLossless)
    (x : ℕ → Fin a) (r j k : ℕ)
    (h : plainBlockRecord C x r j = plainBlockRecord C x r k) :
    blockAt r x j = blockAt r x k := by
  let p := C.endState (prefixList x (j*r))
  let s := C.endState (prefixList x (k*r))
  have hs : p = s := by
    have hh := congrArg (fun z : Fin q × (Fin q × List (Fin b)) => z.1) h
    exact hh
  have he : C.runFrom p (List.ofFn (blockAt r x j)) =
      C.runFrom p (List.ofFn (blockAt r x k)) := by
    apply Prod.ext
    · have hh := congrArg (fun z => z.2.1) h
      change (C.runFrom p (List.ofFn (blockAt r x j))).1 =
        (C.runFrom s (List.ofFn (blockAt r x k))).1 at hh
      rw [← hs] at hh
      exact hh
    · funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      have hh := congrArg (fun z => z.2.2) h
      change (C.runFrom p (List.ofFn (blockAt r x j))).2 0 =
        (C.runFrom s (List.ofFn (blockAt r x k))).2 0 at hh
      rw [← hs] at hh
      exact hh
  exact List.ofFn_injective
    (reachableRecordStatement_holds a b 1 q ha hb Nat.one_pos C hC p
      ⟨prefixList x (j*r),rfl⟩ he)

private theorem plain_segment_success {a : ℕ} (ha : 2 ≤ a)
    (M : Transducer a 1) (x : ℕ → Fin a) (h : M.Accepts (input1 x))
    (t r : ℕ) :
    let C := plainCompletion M
    let p := C.endState (prefixList x t)
    let w := prefixList (fun i => x (t+i)) r
    unaryRunFrom M p w = some ((C.runFrom p w).1,(C.runFrom p w).2 0) := by
  let C := plainCompletion M
  let p := C.endState (prefixList x t)
  let w := prefixList (fun i => x (t+i)) r
  change unaryRunFrom M p w = some ((C.runFrom p w).1,(C.runFrom p w).2 0)
  have hp := plain_prefix_success ha M x h t
  have ht := plain_prefix_success ha M x h (t+r)
  rw [prefix_add, plain_unary_append, hp, Option.bind_some] at ht
  change (unaryRunFrom M p w).map
    (fun s => (s.1, C.output (prefixList x t) 0 ++ s.2)) = _ at ht
  cases hw : unaryRunFrom M p w with
  | none => simp [hw] at ht
  | some z =>
      have hz := plain_completion_run M p w z hw
      rw [hz]

private def plainReplace {a r : ℕ} (x : ℕ → Fin a) (t : ℕ)
    (v : Fin r → Fin a) (i : ℕ) : Fin a :=
  if h : t ≤ i ∧ i < t+r then v ⟨i-t,by omega⟩ else x i

private theorem plain_replace_before {a r : ℕ} (x : ℕ → Fin a) (t : ℕ)
    (v : Fin r → Fin a) :
    prefixList (plainReplace x t v) t = prefixList x t := by
  unfold prefixList
  apply congrArg (fun f : Fin t → Fin a => List.ofFn f)
  funext i
  have hi := i.isLt
  unfold plainReplace
  rw [dif_neg (by omega : ¬ (t ≤ i.val ∧ i.val < t+r))]

private theorem plain_replace_inside {a r : ℕ} (x : ℕ → Fin a) (t : ℕ)
    (v : Fin r → Fin a) (i : Fin r) :
    plainReplace x t v (t+i.val) = v i := by
  have hi := i.isLt
  unfold plainReplace
  rw [dif_pos (by omega : t ≤ t+i.val ∧ t+i.val < t+r)]
  apply congrArg v
  apply Fin.ext
  change t + i.val - t = i.val
  omega

private theorem plain_replace_after {a r : ℕ} (x : ℕ → Fin a) (t : ℕ)
    (v : Fin r → Fin a) (i : ℕ) :
    plainReplace x t v (t+r+i) = x (t+r+i) := by
  unfold plainReplace
  rw [dif_neg (by omega : ¬ (t ≤ t+r+i ∧ t+r+i < t+r))]

private theorem plain_none_add {a : ℕ} (M : Transducer a 1)
    (x : ℕ → Fin a) (t n : ℕ) (h : M.config (input1 x) t = none) :
    M.config (input1 x) (t+n) = none := by
  induction n with
  | zero => exact h
  | succ n ih =>
      change (M.config (input1 x) (t+n)).bind (M.next (input1 x)) = none
      exact congrArg (fun o => o.bind (M.next (input1 x))) ih

private theorem plain_same_suffix {a : ℕ} (ha : 2 ≤ a) (M : Transducer a 1)
    (x z y : ℕ → Fin a) (cut : ℕ) (hx : M.Computes (input1 x) y)
    (htail : ∀ t ≥ cut, M.config (input1 z) t = M.config (input1 x) t) :
    M.Computes (input1 z) y := by
  have h := hx.1
  have hlate (t : ℕ) (ht : cut ≤ t) :
      M.config (input1 z) t = some (plainConfig M x h t) :=
    (htail t ht).trans (plain_config_eq M x h t)
  have hdefined (t : ℕ) : (M.config (input1 z) t).isSome := by
    cases he : M.config (input1 z) t with
    | none =>
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_max_left t cut)
        have hn := plain_none_add M z t d he
        rw [← hd, hlate (max t cut) (le_max_right t cut)] at hn
        cases hn
    | some c => rfl
  refine ⟨⟨hdefined,?_,?_⟩,?_⟩
  · intro i N
    let t := max N cut
    have hp := ((unaryRunCorrespondenceStatement_holds a ha M x t
      (plainConfig M x h t)).mp (plain_config_eq M x h t)).2 i
    exact ⟨t,plainConfig M x h t,hlate t (le_max_right N cut),
      (le_max_left N cut).trans hp.symm.le⟩
  · intro N
    obtain ⟨s,c,hc,hN⟩ := h.2.2 N
    let t := max s cut
    have hp := M.config_out_prefix (input1 x) (le_max_left s cut)
      hc (plain_config_eq M x h t)
    exact ⟨t,plainConfig M x h t,hlate t (le_max_right s cut),
      hN.trans hp.length_le⟩
  · intro t c hc
    let s := max t cut
    let d := plainConfig M x h s
    have hd : M.config (input1 z) s = some d := hlate s (le_max_right t cut)
    have hp := M.config_out_prefix (input1 z) (le_max_left t cut) hc hd
    have he : d.out = prefixList y d.out.length :=
      hx.2 s d (plain_config_eq M x h s)
    have hle := hp.length_le
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le hle
    calc
      c.out = d.out.take c.out.length := List.prefix_iff_eq_take.mp hp
      _ = (prefixList y d.out.length).take c.out.length :=
        congrArg (List.take c.out.length) he
      _ = prefixList y c.out.length := by
        rw [hl,prefix_add,List.take_left' (prefix_length y c.out.length)]

private theorem plain_replace_injective {a r : ℕ} (ha : 2 ≤ a)
    (M : Transducer a 1) (hM : OneToOne M) (x : ℕ → Fin a)
    (h : M.Accepts (input1 x)) (t : ℕ) (v : Fin r → Fin a)
    (he : unaryRunFrom M ((plainCompletion M).endState (prefixList x t))
        (List.ofFn v) =
      unaryRunFrom M ((plainCompletion M).endState (prefixList x t))
        (prefixList (fun i => x (t+i)) r)) :
    (fun i : Fin r => x (t+i.val)) = v := by
  let z := plainReplace x t v
  have hpre : prefixList z t = prefixList x t := plain_replace_before x t v
  have hmid : prefixList (fun i => z (t+i)) r = List.ofFn v := by
    unfold prefixList
    apply congrArg (fun f : Fin r → Fin a => List.ofFn f)
    funext i
    exact plain_replace_inside x t v i
  have hsame : unaryRunFrom M M.start (prefixList z (t+r)) =
      unaryRunFrom M M.start (prefixList x (t+r)) := by
    rw [prefix_add z t r,prefix_add x t r,hpre,hmid,
      plain_unary_append,plain_unary_append,plain_prefix_success ha M x h t,
      Option.bind_some,he]
    rfl
  have htail (s : ℕ) (hs : t+r ≤ s) :
      M.config (input1 z) s = M.config (input1 x) s := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hs
    have ht : (fun i => z (t+r+i)) = fun i => x (t+r+i) :=
      funext (plain_replace_after x t v)
    have hu : unaryRunFrom M M.start (prefixList z (t+r+n)) =
        unaryRunFrom M M.start (prefixList x (t+r+n)) := by
      rw [prefix_add z (t+r) n,prefix_add x (t+r) n,ht,
        plain_unary_append,plain_unary_append,hsame]
    let c := plainConfig M x h (t+r+n)
    have hc : M.config (input1 x) (t+r+n) = some c :=
      plain_config_eq M x h _
    rw [hc]
    apply (unaryRunCorrespondenceStatement_holds a ha M z (t+r+n) c).mpr
    have hr := (unaryRunCorrespondenceStatement_holds a ha M x (t+r+n) c).mp hc
    exact ⟨hu.trans hr.1,hr.2⟩
  let y := acceptedOutput M (input1 x) h
  have hx : M.Computes (input1 x) y := M.acceptedOutput_computes (input1 x) h
  have hz := plain_same_suffix ha M x z y (t+r) hx htail
  have heq := hM x z y hx hz
  funext i
  exact (congrFun heq (t+i.val)).trans (plain_replace_inside x t v i)

/-- D8: the completion's local records distinguish equal-size input
blocks on an accepting run of a one-to-one partial unary transducer.
The replacement proof never assumes global productivity or totality. -/
theorem plain_completion_collision {a : ℕ} (ha : 2 ≤ a)
    (M : Transducer a 1) (hM : OneToOne M) (x : ℕ → Fin a)
    (hacc : M.Accepts (input1 x)) (r j k : ℕ)
    (he : plainBlockRecord (plainCompletion M) x r j =
      plainBlockRecord (plainCompletion M) x r k) :
    blockAt r x j = blockAt r x k := by
  let C := plainCompletion M
  let p := C.endState (prefixList x (j*r))
  let s := C.endState (prefixList x (k*r))
  let u := List.ofFn (blockAt r x j)
  let v := List.ofFn (blockAt r x k)
  have hp : p = s := by
    have hh := congrArg (fun z : Fin M.size × (Fin M.size × List (Fin a)) => z.1) he
    exact hh
  have hs : (C.runFrom p u).1 = (C.runFrom s v).1 :=
    congrArg (fun z => z.2.1) he
  have ho : (C.runFrom p u).2 0 = (C.runFrom s v).2 0 :=
    congrArg (fun z => z.2.2) he
  have hu : unaryRunFrom M p u = some ((C.runFrom p u).1,(C.runFrom p u).2 0) :=
    plain_segment_success ha M x hacc (j*r) r
  have hv : unaryRunFrom M s v = some ((C.runFrom s v).1,(C.runFrom s v).2 0) :=
    plain_segment_success ha M x hacc (k*r) r
  have hr : unaryRunFrom M p v = unaryRunFrom M p u := by
    have hv' : unaryRunFrom M p v = some ((C.runFrom p v).1,(C.runFrom p v).2 0) := by
      rw [hp]
      exact hv
    rw [← hp] at hs ho
    rw [hv',hu,hs,ho]
  exact plain_replace_injective ha M hM x hacc (j*r) (blockAt r x k) hr

end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.plain_completion_rate
#print axioms Agafonov.Becher.A2.plain_lossless_collision
#print axioms Agafonov.Becher.A2.plain_completion_collision
