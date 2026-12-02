import Agafonov.Becher.A2PlainCodes
import Agafonov.Becher.A2Compilers
import Agafonov.Becher.A2Theorems

/-!
# Plain compression rate compatibility

Becher and Heiber, Normal numbers and finite automata, TCS 477 (2013),
Section 2.2, Definition 5, Lemma 4 and D8. Finite records from an
accepted run give stateless prefix codes with arbitrarily small rate
overhead, in either output alphabet. The positive-stride sampling
identity is essential: arbitrary cofinal subsequences do not suffice.
-/

namespace Agafonov.Becher.A2

open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

private theorem plain_margin {R s : ℝ≥0∞} (h : R < s) :
    ∃ (t : ℝ≥0∞) (ε : ℝ), 0 < ε ∧ R < t ∧ t+ENNReal.ofReal ε < s := by
  obtain ⟨t,hrt,hts⟩ := exists_between h
  obtain ⟨u,htu,hus⟩ := exists_between hts
  have ht : t ≠ ∞ := ne_top_of_lt hts
  have hu : u ≠ ∞ := ne_top_of_lt hus
  let ε := u.toReal-t.toReal
  have hε : 0 < ε := sub_pos.mpr ((ENNReal.toReal_lt_toReal ht hu).mpr htu)
  have he : t+ENNReal.ofReal ε = u := by
    calc
      _ = ENNReal.ofReal t.toReal+ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_toReal ht]
      _ = ENNReal.ofReal (t.toReal+ε) :=
        (ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le).symm
      _ = ENNReal.ofReal u.toReal := by
        apply congrArg ENNReal.ofReal
        change t.toReal+(u.toReal-t.toReal) = u.toReal
        ring
      _ = u := ENNReal.ofReal_toReal hu
  refine ⟨t,ε,hε,hrt,?_⟩
  rw [he]
  exact hus

private theorem plain_stride_tendsto (r : ℕ) (hr : 0 < r) :
    Tendsto (fun n : ℕ => n*r) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro N
  refine ⟨N,fun n hn => ?_⟩
  have hh := Nat.mul_le_mul_left n (show 1 ≤ r by omega)
  rw [Nat.mul_one] at hh
  exact hn.trans hh

private theorem plain_liminf_bound {a b q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (C : SequentialTable a b 1 q) (x : ℕ → Fin a) (r : ℕ) (hr : 0 < r)
    (F : ℕ → ℝ≥0∞) (t : ℝ≥0∞) (ε : ℝ)
    (ht : C.streamRate ha hb x < t)
    (hF : ∀ n, 0 < n → F n ≤ C.prefixRatio ha hb x (n*r)+ENNReal.ofReal ε) :
    liminf F atTop ≤ t+ENNReal.ofReal ε := by
  have hrate : liminf (fun n : ℕ => C.prefixRatio ha hb x (n*r)) atTop =
      C.streamRate ha hb x := by
    rw [multiplesRateStatement_holds a b 1 q ha hb Nat.one_pos C x r hr]
    apply liminf_congr
    exact Eventually.of_forall (fun n => congrArg (C.prefixRatio ha hb x) (Nat.mul_comm n r))
  have hh : liminf (fun n : ℕ => C.prefixRatio ha hb x (n*r)) atTop < t :=
    by rw [hrate]; exact ht
  have hf : ∃ᶠ n : ℕ in atTop, C.prefixRatio ha hb x (n*r) < t :=
    frequently_lt_of_liminf_lt (h := hh)
  apply liminf_le_of_frequently_le'
  exact (hf.and_eventually (eventually_ge_atTop (1 : ℕ))).mono
    (fun n hn => (hF n hn.2).trans (add_le_add hn.1.le le_rfl))

private theorem plain_flatMap_range {β : Type} (f : ℕ → List β) (n : ℕ) :
    ((List.range n).flatMap f).length = ∑ j ∈ Finset.range n, (f j).length := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,
        List.length_append,Finset.sum_range_succ,ih]

private theorem plain_block_output {a r : ℕ}
    (hr : 0 < r) (code : (Fin r → Fin a) → List (Fin a))
    (x : ℕ → Fin a) (n : ℕ) :
    (blockOut r (fun u : Fin 1 → Fin r → Fin a => code (u 0))
      (input1 x) (n*r)).length = plainCodedLength code x n := by
  unfold blockOut
  rw [Nat.mul_div_cancel n hr]
  exact plain_flatMap_range (fun j => code (blockAt r x j)) n

private theorem plain_unary_code_free {a r : ℕ}
    (code : (Fin r → Fin a) → List (Fin a)) (hfree : PrefixFree code) :
    PrefixFree (fun u : Fin 1 → Fin r → Fin a => code (u 0)) := by
  intro u v huv hpre
  apply hfree (u 0) (v 0) _ hpre
  intro he
  apply huv
  funext i
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  exact he

private theorem plain_self_unit {a : ℕ} (ha : 2 ≤ a) : informationUnit a a = 1 := by
  unfold informationUnit
  apply Real.logb_self_eq_one
  exact_mod_cast (show 1 < a by omega)

/-- D8, first rate approximation: a finite lossless sequential table
can be approximated at any strict rate threshold by a one-to-one
productive unary transducer in the original input alphabet. -/
theorem rate_approximation_to_holds :
    ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (q : ℕ)
      (C : SequentialTable a b 1 q), C.FiniteLossless →
      ∀ (x : ℕ → Fin a) (s : ℝ≥0∞), C.streamRate ha hb x < s →
        ∃ M : Transducer a 1, OneToOne M ∧ M.Accepts (input1 x) ∧
          M.ratio Nat.one_pos (input1 x) < s := by
  intro a b ha hb q C hC x s hs
  obtain ⟨t,ε,hε,ht,hmargin⟩ := plain_margin hs
  obtain ⟨r,hr,code,hfree,hne,hbound⟩ := plain_code_approximation ha hb ha C x
    (fun r j k => plain_lossless_collision ha hb C hC x r j k) ε hε
  let enc (u : Fin 1 → Fin r → Fin a) := code (u 0)
  have ha' : 1 ≤ a := by omega
  let M := blockTransducer r ha' hr Nat.one_pos enc
  have henc : PrefixFree enc := plain_unary_code_free code hfree
  have hencne (u : Fin 1 → Fin r → Fin a) : enc u ≠ [] := hne (u 0)
  refine ⟨M,blockTransducer_oneToOne r ha' hr enc henc hencne,
    blockTransducer_accepts r ha' hr Nat.one_pos enc hencne (input1 x),?_⟩
  let F (m : ℕ) : ℝ≥0∞ :=
    if m = 0 then 0 else ((blockOut r enc (input1 x) m).length : ℝ≥0∞)/(m : ℝ≥0∞)
  have hrate : M.ratio Nat.one_pos (input1 x) = liminf F atTop :=
    blockTransducer_ratio r ha' hr Nat.one_pos enc (input1 x)
  have hpoint (n : ℕ) (hn : 0 < n) :
      F (n*r) ≤ C.prefixRatio ha hb x (n*r)+ENNReal.ofReal ε := by
    have hm : n*r ≠ 0 := Nat.mul_ne_zero hn.ne' hr.ne'
    have h := hbound n hn
    rw [plain_self_unit ha,ENNReal.ofReal_one,mul_one] at h
    change (if n*r = 0 then 0 else
      ((blockOut r (fun u : Fin 1 → Fin r → Fin a => code (u 0))
        (input1 x) (n*r)).length : ℝ≥0∞)/((n*r : ℕ) : ℝ≥0∞)) ≤ _
    rw [if_neg hm,plain_block_output hr code x n]
    exact h
  have hlim := plain_liminf_bound ha hb C x r hr (fun n => F (n*r)) t ε ht hpoint
  rw [hrate]
  exact ((plain_stride_tendsto r hr).liminf_le_liminf_comp (u := F)).trans_lt
    (hlim.trans_lt hmargin)

private def plainMacro {a b r : ℕ} (code : (Fin r → Fin a) → List (Fin b)) :
    SequentialTable (groupedCard a r) b 1 1 where
  start := 0
  step _ w := (0,fun _ => code (blockWordEquiv a r w))

private theorem plain_macro_run {a b r : ℕ}
    (code : (Fin r → Fin a) → List (Fin b)) (p : Fin 1)
    (u : List (Fin (groupedCard a r))) :
    ((plainMacro code).runFrom p u).2 0 =
      u.flatMap (fun w => code (blockWordEquiv a r w)) := by
  induction u generalizing p with
  | nil => rfl
  | cons w u ih =>
      change code (blockWordEquiv a r w) ++ ((plainMacro code).runFrom 0 u).2 0 =
        code (blockWordEquiv a r w) ++ u.flatMap (fun z => code (blockWordEquiv a r z))
      rw [ih 0]

private theorem plain_macro_lossless {a b r : ℕ}
    (code : (Fin r → Fin a) → List (Fin b)) (hfree : PrefixFree code)
    (hne : ∀ w, code w ≠ []) : (plainMacro code).FiniteLossless := by
  let f (w : Fin (groupedCard a r)) := code (blockWordEquiv a r w)
  have hf : PrefixFree f := by
    intro u v huv he
    exact hfree _ _ (fun hh => huv ((blockWordEquiv a r).injective hh)) he
  intro u v he
  have hh := congrArg (fun z : Fin 1 × (Fin 1 → List (Fin b)) => z.2 0) he
  change ((plainMacro code).runFrom 0 u).2 0 =
    ((plainMacro code).runFrom 0 v).2 0 at hh
  rw [plain_macro_run,plain_macro_run] at hh
  change u.flatMap f = v.flatMap f at hh
  have hp := flatMap_cancel b f hf (fun w => hne (blockWordEquiv a r w)) u v
    (by rw [hh])
  have hp' := flatMap_cancel b f hf (fun w => hne (blockWordEquiv a r w)) v u
    (by rw [hh])
  exact hp.eq_of_length_le hp'.length_le

private theorem plain_prefix_snoc {α : Type} (x : ℕ → α) (n : ℕ) :
    prefixList x (n+1) = prefixList x n ++ [x n] := by
  have hs : prefixList (fun i => x (n+i)) 1 = [x n] := by simp [prefixList]
  rw [prefix_add,hs]

private theorem plain_macro_length {a b r : ℕ}
    (code : (Fin r → Fin a) → List (Fin b)) (x : ℕ → Fin a) (n : ℕ) :
    (plainMacro code).totalLength (prefixList (groupedStream r x) n) =
      plainCodedLength code x n := by
  unfold SequentialTable.totalLength SequentialTable.output SequentialTable.record
  rw [Fin.sum_univ_one,plain_macro_run]
  induction n with
  | zero => simp [plainCodedLength]
  | succ n ih =>
      rw [plain_prefix_snoc,List.flatMap_append,List.flatMap_singleton,
        List.length_append,ih]
      unfold plainCodedLength
      rw [Finset.sum_range_succ,groupedStream_decode]

private theorem plain_macro_prefixRatio {a b r : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hr : 0 < r) (code : (Fin r → Fin a) → List (Fin b)) (x : ℕ → Fin a)
    (n : ℕ) (hn : 0 < n) :
    (plainMacro code).prefixRatio (groupedCard_ge_two a r ha hr) hb (groupedStream r x) n =
      (plainCodedLength code x n : ℝ≥0∞)/
        (((n*r : ℕ) : ℝ≥0∞)*ENNReal.ofReal (informationUnit a b)) := by
  rw [SequentialTable.prefixRatio,if_neg hn.ne',plain_macro_length,
    a2_grouped_informationUnit,ENNReal.ofReal_mul (Nat.cast_nonneg r),
    ENNReal.ofReal_natCast,Nat.cast_mul,← mul_assoc]

/-- D8, reverse rate approximation: on an accepted input the records
of a one-to-one partial unary transducer suffice to construct a total
finite lossless table in any prescribed output alphabet. -/
theorem rate_approximation_from_holds :
    ∀ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
      (M : Transducer a 1), OneToOne M →
      ∀ (x : ℕ → Fin a), M.Accepts (input1 x) →
        ∀ s : ℝ≥0∞, M.ratio Nat.one_pos (input1 x) < s →
          ∃ (q : ℕ) (C : SequentialTable a b 1 q),
            C.FiniteLossless ∧ C.streamRate ha hb x < s := by
  intro a b ha hb M hM x hacc s hs
  let C := plainCompletion M
  have hrate : C.streamRate ha ha x = M.ratio Nat.one_pos (input1 x) :=
    plain_completion_rate ha M x hacc
  have hCs : C.streamRate ha ha x < s := by rw [hrate]; exact hs
  obtain ⟨t,ε,hε,ht,hmargin⟩ := plain_margin hCs
  obtain ⟨r,hr,code,hfree,hne,hbound⟩ := plain_code_approximation ha ha hb C x
    (fun r j k => plain_completion_collision ha M hM x hacc r j k) ε hε
  let D := plainMacro code
  have hD : D.FiniteLossless := plain_macro_lossless code hfree hne
  let ha' := groupedCard_ge_two a r ha hr
  have hpoint (n : ℕ) (hn : 0 < n) :
      D.prefixRatio ha' hb (groupedStream r x) n ≤
        C.prefixRatio ha ha x (n*r)+ENNReal.ofReal ε := by
    change (plainMacro code).prefixRatio ha' hb (groupedStream r x) n ≤ _
    rw [plain_macro_prefixRatio ha hb hr code x n hn]
    exact hbound n hn
  have hlim := plain_liminf_bound ha ha C x r hr
    (D.prefixRatio ha' hb (groupedStream r x)) t ε ht hpoint
  have hDrate : D.streamRate ha' hb (groupedStream r x) < s :=
    hlim.trans_lt hmargin
  obtain ⟨q,E,hE,_,hE_rate⟩ :=
    (alphabetPowerCompilersStatement_holds a b r ha hb hr).2 1 D hD
  refine ⟨q,E,hE,?_⟩
  rw [hE_rate x]
  exact hDrate

/-- D8: the two strict approximations identify the accepted-stream
infimum with the finite-record infimum in every output alphabet. -/
theorem plainRatioCompatibilityStatement_holds : plainRatioCompatibilityStatement :=
  plainRatioCompatibility_of_rate_approximation rate_approximation_to_holds
    rate_approximation_from_holds

/-- The characterization theorem, normality implies incompressibility. -/
theorem normalIncompressibleStatement_holds : normalIncompressibleStatement :=
  normalIncompressibleStatement_of_lemmas plainRatioCompatibilityStatement_holds

/-- The characterization theorem, nonnormality implies strict compressibility. -/
theorem nonnormalCompressibleStatement_holds : nonnormalCompressibleStatement :=
  nonnormalCompressibleStatement_of_lemmas plainRatioCompatibilityStatement_holds
    compressibilityInfimumStatement_holds

/-- The characterization theorem, both finite-record equivalences. -/
theorem finiteRecordCharacterizationStatement_holds : finiteRecordCharacterizationStatement :=
  finiteRecordCharacterizationStatement_of_lemmas plainRatioCompatibilityStatement_holds
    compressibilityInfimumStatement_holds

end

end Agafonov.Becher.A2

#print axioms Agafonov.Becher.A2.rate_approximation_to_holds
#print axioms Agafonov.Becher.A2.rate_approximation_from_holds
#print axioms Agafonov.Becher.A2.plainRatioCompatibilityStatement_holds
#print axioms Agafonov.Becher.A2.normalIncompressibleStatement_holds
#print axioms Agafonov.Becher.A2.nonnormalCompressibleStatement_holds
#print axioms Agafonov.Becher.A2.finiteRecordCharacterizationStatement_holds
