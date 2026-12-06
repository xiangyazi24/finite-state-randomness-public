module
public import Agafonov.Algthermo.Heads.PairingRegenerationLaw
public import Agafonov.Algthermo.Heads.PairingFlagRuns
@[expose] public section

/-!
# Unique excursion decomposition of the pairing flags

In the adaptive three-head separation (§3.2), each excursion is
determined by its two flag words. Streams with arbitrarily late
zeros admit the decomposition at every excursion boundary.
-/

namespace Agafonov.Algthermo.Heads

open MeasureTheory Filter Multihead
open scoped ENNReal Classical

/-- The two consumed flag words on a matching excursion. -/
def MatchingPairingExcursion (A B : ℕ → Fin 2) (e : PairingExcursion) : Prop :=
  prefixList A e.firstFlags.length = e.firstFlags ∧
    prefixList B e.secondFlags.length = e.secondFlags

private theorem flagPrefix_one_iff (f : ℕ → Fin 2) (a : Fin 2) :
    prefixList f ([a] : List (Fin 2)).length = [a] ↔ f 0 = a := by
  change prefixList f (0+1) = [a] ↔ _
  rw [AdaptiveMultiheadGambler.prefixList_snoc',prefix_zero,List.nil_append,List.singleton_inj]

private theorem flagPrefix_run_iff (f : ℕ → Fin 2) (n : ℕ) :
    prefixList f (List.replicate (n+1) (1 : Fin 2)++[0]).length = List.replicate (n+1) 1++[0] ↔
      (∀ i < n+1, f i = 1) ∧ f (n+1) = 0 := by
  simp only [List.length_append,List.length_replicate,List.length_singleton]
  rw [AdaptiveMultiheadGambler.prefixList_snoc']
  constructor
  · intro h
    obtain ⟨hu,hv⟩ := List.append_inj h (by simp)
    refine ⟨?_,List.singleton_inj.mp hv⟩
    intro i hi
    have H := congrArg (fun r : List (Fin 2) => r[i]?) hu
    have hi₁ : i < (prefixList f (n+1)).length := by rwa [prefix_length]
    have hi₂ : i < (List.replicate (n+1) (1 : Fin 2)).length := by rwa [List.length_replicate]
    rw [List.getElem?_eq_getElem hi₁,List.getElem?_eq_getElem hi₂,Option.some.injEq] at H
    simpa only [prefixList,List.getElem_ofFn,List.getElem_replicate] using H
  · rintro ⟨h,hz⟩
    congr 1
    · apply List.ext_getElem (by simp)
      intro i hi _
      have hi' : i < n+1 := by simpa only [prefix_length] using hi
      simpa only [prefixList,List.getElem_ofFn,List.getElem_replicate] using h i hi'
    · rw [hz]

private theorem matchingPairingExcursion_equal (A B : ℕ → Fin 2) (a : Fin 2) :
    MatchingPairingExcursion A B (.equal a) ↔ A 0 = a ∧ B 0 = a := by
  simp only [MatchingPairingExcursion,PairingExcursion.firstFlags,PairingExcursion.secondFlags,flagPrefix_one_iff]

private theorem matchingPairingExcursion_first (A B : ℕ → Fin 2) (n : ℕ) :
    MatchingPairingExcursion A B (.first n) ↔
      ((∀ i < n+1, A i = 1) ∧ A (n+1) = 0) ∧ B 0 = 0 := by
  simp only [MatchingPairingExcursion,PairingExcursion.firstFlags,PairingExcursion.secondFlags,
    flagPrefix_run_iff,flagPrefix_one_iff]

private theorem matchingPairingExcursion_second (A B : ℕ → Fin 2) (n : ℕ) :
    MatchingPairingExcursion A B (.second n) ↔
      A 0 = 0 ∧ (∀ i < n+1, B i = 1) ∧ B (n+1) = 0 := by
  simp only [MatchingPairingExcursion,PairingExcursion.firstFlags,PairingExcursion.secondFlags,
    flagPrefix_run_iff,flagPrefix_one_iff]

/-- The final round of a parsed excursion synchronizes the pairing cursors. -/
theorem matchingPairingExcursion_last_sync {A B : ℕ → Fin 2} {e : PairingExcursion}
    (h : MatchingPairingExcursion A B e) : pairingSync A B (e.rounds-1) := by
  cases e with
  | equal a =>
      obtain ⟨ha,hb⟩ := (matchingPairingExcursion_equal A B a).mp h
      exact ha.trans hb.symm
  | first n =>
      obtain ⟨⟨ha,ha₀⟩,hb₀⟩ := (matchingPairingExcursion_first A B n).mp h
      exact (pairingExcursion_first A B (n+1) ha ha₀ hb₀).2.1
  | second n =>
      obtain ⟨ha₀,hb,hb₀⟩ := (matchingPairingExcursion_second A B n).mp h
      exact (pairingExcursion_second A B (n+1) hb hb₀ ha₀).2.1

/-- A pair of flag streams matches at most one excursion. -/
theorem matchingPairingExcursion_unique {A B : ℕ → Fin 2} {e e' : PairingExcursion}
    (h : MatchingPairingExcursion A B e) (h' : MatchingPairingExcursion A B e') : e = e' := by
  have hfirst (f : ℕ → Fin 2) (n m : ℕ) (hn : (∀ i < n+1, f i = 1) ∧ f (n+1) = 0)
      (hm : (∀ i < m+1, f i = 1) ∧ f (m+1) = 0) : n = m := by
    rcases lt_trichotomy n m with hlt | he | hgt
    · exact ((by decide : (0 : Fin 2) ≠ 1)
        (hn.2.symm.trans (hm.1 _ (Nat.succ_lt_succ hlt)))).elim
    · exact he
    · exact ((by decide : (0 : Fin 2) ≠ 1)
        (hm.2.symm.trans (hn.1 _ (Nat.succ_lt_succ hgt)))).elim
  have h0 : (0 : Fin 2) ≠ 1 := by decide
  have h1 : (1 : Fin 2) ≠ 0 := Ne.symm h0
  cases e <;> cases e' <;>
    simp only [matchingPairingExcursion_equal,matchingPairingExcursion_first,
      matchingPairingExcursion_second] at h h'
  · exact congrArg PairingExcursion.equal (h.1.symm.trans h'.1)
  · exact (h1 ((h'.1.1 0 (Nat.succ_pos _)).symm.trans (h.1.trans (h.2.symm.trans h'.2)))).elim
  · exact (h1 ((h'.2.1 0 (Nat.succ_pos _)).symm.trans (h.2.trans (h.1.symm.trans h'.1)))).elim
  · exact (h1 ((h.1.1 0 (Nat.succ_pos _)).symm.trans (h'.1.trans (h'.2.symm.trans h.2)))).elim
  · exact congrArg PairingExcursion.first (hfirst A _ _ h.1 h'.1)
  · exact (h1 ((h.1.1 0 (Nat.succ_pos _)).symm.trans h'.1)).elim
  · exact (h1 ((h.2.1 0 (Nat.succ_pos _)).symm.trans (h'.2.trans (h'.1.symm.trans h.1)))).elim
  · exact (h1 ((h'.1.1 0 (Nat.succ_pos _)).symm.trans h.1)).elim
  · exact congrArg PairingExcursion.second (hfirst B _ _ h.2 h'.2)

private theorem flagFirstZero_run (f : ℕ → Fin 2) (h₀ : f 0 = 1) (h : ∃ i, f i = 0) :
    ∃ n, (∀ i < n+1, f i = 1) ∧ f (n+1) = 0 := by
  let m := Nat.find h
  have hm : f m = 0 := Nat.find_spec h
  have hm₀ : 0 < m := Nat.pos_of_ne_zero (fun he => by
    rw [he,h₀] at hm
    exact (by decide : (1 : Fin 2) ≠ 0) hm)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hm₀.ne'
  refine ⟨n,fun i hi => ?_,by rwa [hn] at hm⟩
  have hne : f i ≠ 0 := Nat.find_min h (by change i < m; rwa [hn])
  generalize f i = a at hne ⊢
  fin_cases a <;> simp_all

/-- If each remaining flag stream contains a zero, the next excursion exists. -/
theorem matchingPairingExcursion_exists (A B : ℕ → Fin 2)
    (hA : ∃ i, A i = 0) (hB : ∃ i, B i = 0) : ∃ e, MatchingPairingExcursion A B e := by
  generalize ha : A 0 = a
  generalize hb : B 0 = b
  fin_cases a <;> fin_cases b
  · exact ⟨.equal 0,(matchingPairingExcursion_equal A B 0).mpr ⟨ha,hb⟩⟩
  · obtain ⟨n,hn⟩ := flagFirstZero_run B hb hB
    exact ⟨.second n,(matchingPairingExcursion_second A B n).mpr ⟨ha,hn⟩⟩
  · obtain ⟨n,hn⟩ := flagFirstZero_run A ha hA
    exact ⟨.first n,(matchingPairingExcursion_first A B n).mpr ⟨hn,hb⟩⟩
  · exact ⟨.equal 1,(matchingPairingExcursion_equal A B 1).mpr ⟨ha,hb⟩⟩

/-- The parsed excursion, with a default on an exhausted flag stream. -/
noncomputable def pairingNextExcursion (A B : ℕ → Fin 2) : PairingExcursion :=
  if h : ∃ e, MatchingPairingExcursion A B e then Classical.choose h else .equal 0

/-- The first `n` parsed excursions, with each consumed flag prefix
removed from its own stream before parsing the next excursion. -/
noncomputable def pairingExcursionPrefix : (ℕ → Fin 2) → (ℕ → Fin 2) → ℕ → List PairingExcursion
  | _, _, 0 => []
  | A, B, n+1 =>
    let e := pairingNextExcursion A B
    e :: pairingExcursionPrefix (fun j => A (e.firstFlags.length+j))
      (fun j => B (e.secondFlags.length+j)) n

/-- The excursion parser returns exactly the requested number of excursions. -/
theorem pairingExcursionPrefix_length (A B : ℕ → Fin 2) (n : ℕ) :
    (pairingExcursionPrefix A B n).length = n := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih => simp only [pairingExcursionPrefix,List.length_cons,ih]

/-- A shorter parser output is the corresponding prefix of a longer one. -/
theorem pairingExcursionPrefix_take (A B : ℕ → Fin 2) {n m : ℕ} (h : n ≤ m) :
    (pairingExcursionPrefix A B m).take n = pairingExcursionPrefix A B n := by
  induction n generalizing m A B with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [pairingExcursionPrefix,List.take_succ_cons,ih _ _ (Nat.le_of_succ_le_succ h)]

/-- The prescribed excursion sequence and its two flag cylinders
describe the same event on streams with arbitrarily late zeros. -/
theorem pairingExcursionPrefix_iff (A B : ℕ → Fin 2) (es : List PairingExcursion)
    (hA : ∀ N, ∃ j, A (N+j) = 0) (hB : ∀ N, ∃ j, B (N+j) = 0) :
    pairingExcursionPrefix A B es.length = es ↔
      prefixList A (es.flatMap PairingExcursion.firstFlags).length = es.flatMap PairingExcursion.firstFlags ∧
      prefixList B (es.flatMap PairingExcursion.secondFlags).length = es.flatMap PairingExcursion.secondFlags := by
  induction es generalizing A B with
  | nil => simp [pairingExcursionPrefix]
  | cons e es ih =>
    have he : ∃ d, MatchingPairingExcursion A B d := matchingPairingExcursion_exists A B
      (by simpa only [Nat.zero_add] using hA 0) (by simpa only [Nat.zero_add] using hB 0)
    have hnext : MatchingPairingExcursion A B (pairingNextExcursion A B) := by
      rw [pairingNextExcursion,dite_eq_left he]
      exact Classical.choose_spec he
    have hAs (L : ℕ) : ∀ N, ∃ j, A (L+(N+j)) = 0 := by
      intro N
      simpa only [Nat.add_assoc] using hA (L+N)
    have hBs (L : ℕ) : ∀ N, ∃ j, B (L+(N+j)) = 0 := by
      intro N
      simpa only [Nat.add_assoc] using hB (L+N)
    simp only [List.length_cons,pairingExcursionPrefix,List.cons.injEq,List.flatMap_cons,List.length_append,
      prefix_add]
    constructor
    · rintro ⟨heq,hseq⟩
      rw [heq] at hnext hseq
      have H := (ih _ _ (hAs e.firstFlags.length) (hBs e.secondFlags.length)).mp hseq
      exact ⟨congrArg₂ List.append hnext.1 H.1,congrArg₂ List.append hnext.2 H.2⟩
    · rintro ⟨ha,hb⟩
      obtain ⟨ha',ha''⟩ := List.append_inj ha (prefix_length _ _)
      obtain ⟨hb',hb''⟩ := List.append_inj hb (prefix_length _ _)
      have heq := matchingPairingExcursion_unique hnext (show MatchingPairingExcursion A B e from ⟨ha',hb'⟩)
      refine ⟨heq,?_⟩
      rw [heq]
      exact (ih _ _ (hAs e.firstFlags.length) (hBs e.secondFlags.length)).mpr ⟨ha'',hb''⟩

/-- The independently fair flag streams give the product law of
prescribed finite excursion sequences. -/
theorem pairingExcursionPrefix_mass {I : Type*} [DecidableEq I] (a b : ℕ → I)
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (es : List PairingExcursion) :
    fairRootLaw I {z | pairingExcursionPrefix (fun n => z (a n))
      (fun n => z (b n)) es.length = es} =
      (es.map (fun e => ((2 : ℝ≥0∞)⁻¹)^(e.firstFlags.length+e.secondFlags.length))).prod := by
  have he (c : ℕ → I) (hc : Function.Injective c) :
      ∀ᵐ z ∂(fairRootLaw I), ∀ N, ∃ j, z (c (N+j)) = 0 := by
    filter_upwards [fairRoot_ae_flagZeros c hc] with z hz
    obtain ⟨J,hJ⟩ := eventually_atTop.mp hz
    intro N
    let j := max J N
    have hN : N ≤ 2^j := (le_max_right _ _).trans Nat.lt_two_pow_self.le
    obtain ⟨a,_,ha⟩ := hJ j (le_max_left _ _) N hN
    exact ⟨a,ha⟩
  have H : {z : I → Fin 2 | pairingExcursionPrefix (fun n => z (a n))
       (fun n => z (b n)) es.length = es} =ᵐ[fairRootLaw I]
      {z | prefixList (fun n => z (a n)) (es.flatMap PairingExcursion.firstFlags).length =
        es.flatMap PairingExcursion.firstFlags ∧
        prefixList (fun n => z (b n)) (es.flatMap PairingExcursion.secondFlags).length =
          es.flatMap PairingExcursion.secondFlags} := by
    filter_upwards [he a ha,he b hb] with z h0 h1
    exact pairingExcursionPrefix_iff (fun n => z (a n)) (fun n => z (b n)) es h0 h1
  rw [measure_congr H]
  exact pairingExcursions_mass a b ha hb hab es

end Agafonov.Algthermo.Heads
