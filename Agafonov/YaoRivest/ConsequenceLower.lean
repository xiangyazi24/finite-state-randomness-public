import Agafonov.YaoRivest.Consequences
import Agafonov.YaoRivest.Theorem1Lower

/-!
# Lower bounds from deterministic closure

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
337–340, Theorems 2–3 and consequence C2.
Complement and regular intersection are assumed precisely in the
forms of the frozen C1 contracts. The grammar is recognized by a
finite saturated separator counter. Extra heads can remain at zero.
-/

namespace Agafonov.MultiheadLanguage

open Agafonov.YaoRivest

private def separatorWeight (a : Sigma3) : ℕ :=
  if a == sep then 1 else 0

private def separatorCount : List Sigma3 → ℕ
  | [] => 0
  | a :: w => separatorWeight a + separatorCount w

private theorem fields_count_aux (w acc : List Sigma3) :
    (List.splitOnPPrepend (· == sep) w acc).length = separatorCount w + 1 := by
  induction w generalizing acc with
  | nil => rfl
  | cons a w ih =>
      by_cases ha : (a == sep) = true
      · have hstep := List.splitOnPPrepend_cons_pos
          (p := fun a : Sigma3 => a == sep) (a := a) (l := w) (acc := acc) ha
        rw [hstep, List.length_cons, List.splitOnP_eq_splitOnPPrepend, ih]
        change separatorCount w + 1 + 1 =
          ((if a == sep then 1 else 0) + separatorCount w) + 1
        rw [ha]
        have hif : (if true = true then (1 : ℕ) else 0) = 1 := by decide
        rw [hif]
        omega
      · have hf : (a == sep) = false := by
          simpa only [Bool.not_eq_true] using ha
        have hstep := List.splitOnPPrepend_cons_neg
          (p := fun a : Sigma3 => a == sep) (a := a) (l := w) (acc := acc) hf
        rw [hstep, ih]
        change separatorCount w + 1 =
          ((if a == sep then 1 else 0) + separatorCount w) + 1
        simp only [hf, Bool.false_eq_true, if_false, Nat.zero_add]

private theorem fields_count (w : List Sigma3) :
    (w.splitOn sep).length = separatorCount w + 1 := by
  exact fields_count_aux w []

private def fieldsDFA (b : ℕ) : DFA Sigma3 (Fin (2*b+2)) where
  start := ⟨0, by omega⟩
  step := fun s a => ⟨min (s.val + separatorWeight a) (2*b+1),
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  accept := {s | s.val + 1 = 2*b}

private theorem fields_eval (b : ℕ) (w : List Sigma3) (s : Fin (2*b+2)) :
    ((fieldsDFA b).evalFrom s w).val =
      min (s.val + separatorCount w) (2*b+1) := by
  induction w generalizing s with
  | nil =>
      change s.val = min (s.val+0) (2*b+1)
      have hs := s.isLt
      have hle : s.val ≤ 2*b+1 := by omega
      exact (Nat.min_eq_left hle).symm
  | cons a w ih =>
      rw [DFA.evalFrom_cons, ih]
      change min (min (s.val+separatorWeight a) (2*b+1) + separatorCount w)
          (2*b+1) =
        min (s.val + (separatorWeight a+separatorCount w)) (2*b+1)
      omega

/-- D4: the grammar of exactly 2b fields is regular, including
empty fields. Saturation distinguishes every overflow from 2b. -/
theorem yr_fields_regular (b : ℕ) :
    Language.IsRegular (show Language Sigma3 from yrFields b) := by
  refine ⟨Fin (2*b+2), inferInstance, fieldsDFA b, ?_⟩
  ext w
  change ((fieldsDFA b).evalFrom (fieldsDFA b).start w).val + 1 = 2*b ↔
    (w.splitOn sep).length = 2*b
  rw [fields_eval, fields_count]
  change min (0 + separatorCount w) (2*b+1) + 1 = 2*b ↔
    separatorCount w + 1 = 2*b
  omega

/-- Theorem 2, necessity: deterministic complement would recognize
the forbidden palindrome language at the same head count. -/
theorem yrTheorem2_lower (hc : c1ComplementStatement) :
    ∀ k, 1 ≤ k → yrLangComplement k ∉ RD Sigma3 k true := by
  intro k hk h
  have hpal : langPal (yrThreshold k) ∈ RD Sigma3 k true := by
    have hh := hc Sigma3 inferInstance k hk true (yrLangComplement k) h
    change ((langPal (yrThreshold k))ᶜ)ᶜ ∈ RD Sigma3 k true at hh
    rw [compl_compl] at hh
    exact hh
  have hbound := lower_bound_heads k (yrThreshold k) (yr_threshold_pos k)
    (yr_rd_subset_r Sigma3 k true hpal)
  change k.choose 2 + 1 ≤ k.choose 2 at hbound
  omega

/-- On a positive fixed grammar, the mismatch language is the
relative complement of the palindrome language. -/
theorem yr_mismatch_inter_fields (b : ℕ) (hb : 1 ≤ b) :
    yrLangMismatch ∩ yrFields b = (langPal b)ᶜ ∩ yrFields b := by
  ext w
  constructor
  · rintro ⟨hm,hf⟩
    exact ⟨(yr_lang_mismatch_on_fields b hb w hf).mp hm,hf⟩
  · rintro ⟨hn,hf⟩
    exact ⟨(yr_lang_mismatch_on_fields b hb w hf).mpr hn,hf⟩

private theorem yr_relative_complement (b : ℕ) (hb : 1 ≤ b) :
    (yrLangMismatch ∩ yrFields b)ᶜ ∩ yrFields b = langPal b := by
  rw [yr_mismatch_inter_fields b hb]
  ext w
  change (¬ (w ∉ langPal b ∧ w ∈ yrFields b)) ∧ w ∈ yrFields b ↔
    w ∈ langPal b
  constructor
  · rintro ⟨hn,hf⟩
    by_contra hp
    exact hn ⟨hp,hf⟩
  · intro hp
    exact ⟨fun hn => hn.1 hp, yr_langPal_subset_fields b hp⟩

/-- Theorem 3, necessity: the fixed regular slice, followed by
complement and a second grammar restriction, would recognize L_b. -/
theorem yrTheorem3_lower (hc : c1ComplementStatement)
    (hi : c1IntersectionRegularStatement) :
    ∀ k, 1 ≤ k → yrLangMismatch ∉ RD Sigma3 k true := by
  intro k hk hm
  let b := yrThreshold k
  have hb : 1 ≤ b := yr_threshold_pos k
  have hg := yr_fields_regular b
  have hs : yrLangMismatch ∩ yrFields b ∈ RD Sigma3 k true :=
    (hi Sigma3 inferInstance k hk true yrLangMismatch (yrFields b) hg).1 hm
  have ht := hc Sigma3 inferInstance k hk true (yrLangMismatch ∩ yrFields b) hs
  have hp := (hi Sigma3 inferInstance k hk true
    (yrLangMismatch ∩ yrFields b)ᶜ (yrFields b) hg).1 ht
  rw [yr_relative_complement b hb] at hp
  have hl := lower_bound_heads k b hb (yr_rd_subset_r Sigma3 k true hp)
  change k.choose 2 + 1 ≤ k.choose 2 at hl
  omega

/-! ### Stationary extra heads and optional sensing -/

private def headEmbed {m k : ℕ} (h : m ≤ k) (i : Fin m) : Fin k :=
  ⟨i.val, lt_of_lt_of_le i.isLt h⟩

private def headExtend {β : Type} (m k : ℕ) (z : β) (f : Fin m → β) :
    Fin k → β :=
  fun i => if h : i.val < m then f ⟨i.val,h⟩ else z

private theorem head_extend_embed {β : Type} {m k : ℕ}
    (h : m ≤ k) (z : β) (f : Fin m → β) (i : Fin m) :
    headExtend m k z f (headEmbed h i) = f i := by
  unfold headExtend headEmbed
  rw [dif_pos i.isLt]

private def headView {α : Type} {m k : ℕ} (h : m ≤ k) (v : View α k) :
    View α m :=
  ⟨fun i => v.letters (headEmbed h i), fun _ _ => false⟩

private def headAction {m k q : ℕ} (a : Action q m) : Action q k :=
  (a.1, headExtend m k false a.2)

private def headMachine {α : Type} {m k q : ℕ} (h : m ≤ k)
    (A : Machine α m q) : Machine α k q := by
  classical
  exact ⟨A.start,A.halt,fun s v =>
    (A.delta s (headView h v)).image (headAction (k := k))⟩

private def headProject {m k q : ℕ} (h : m ≤ k) (c : Config k q) :
    Config m q := ⟨c.state,fun i => c.pos (headEmbed h i)⟩

private def headConfig {m k q : ℕ} (c : Config m q) : Config k q :=
  ⟨c.state,headExtend m k 0 c.pos⟩

private theorem head_observe_project {α : Type} {m k q : ℕ}
    (h : m ≤ k) (sense : Bool) (w : List α) (c : Config k q) :
    headView h (observe sense w c) = observe false w (headProject h c) := rfl

private theorem head_observe_extend {α : Type} {m k q : ℕ}
    (h : m ≤ k) (sense : Bool) (w : List α) (c : Config m q) :
    headView h (observe sense w (headConfig (k := k) c)) =
      observe false w c := by
  have he : (fun i : Fin m => w[headExtend m k 0 c.pos (headEmbed h i)]?) =
      (fun i : Fin m => w[c.pos i]?) := by
    funext i
    rw [head_extend_embed]
  change View.mk (fun i : Fin m => w[headExtend m k 0 c.pos (headEmbed h i)]?)
    (fun _ _ => false) = View.mk (fun i : Fin m => w[c.pos i]?) (fun _ _ => false)
  rw [he]

private theorem head_step_extend {α : Type} {m k q : ℕ}
    (h : m ≤ k) (A : Machine α m q) (sense : Bool) (w : List α)
    (c d : Config m q) (hs : Step false A w c d) :
    Step sense (headMachine h A) w (headConfig c) (headConfig d) := by
  classical
  rcases hs with ⟨hh,a,ha,hd,hm,hb⟩
  refine ⟨hh,headAction (k := k) a,?_,hd,?_,?_⟩
  · change headAction (k := k) a ∈
      (A.delta c.state (headView h (observe sense w (headConfig c)))).image
        (headAction (k := k))
    rw [head_observe_extend h sense w c]
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  · intro i
    change headExtend m k 0 d.pos i =
      headExtend m k 0 c.pos i + (headExtend m k false a.2 i).toNat
    by_cases hi : i.val < m
    · simpa only [headExtend,dif_pos hi] using hm ⟨i.val,hi⟩
    · simp only [headExtend,dif_neg hi,Bool.toNat_false,Nat.add_zero]
  · intro i
    change headExtend m k 0 d.pos i ≤ w.length
    by_cases hi : i.val < m
    · simpa only [headExtend,dif_pos hi] using hb ⟨i.val,hi⟩
    · rw [headExtend,dif_neg hi]
      exact Nat.zero_le _

private theorem head_step_project {α : Type} {m k q : ℕ}
    (h : m ≤ k) (A : Machine α m q) (sense : Bool) (w : List α)
    (c d : Config k q) (hs : Step sense (headMachine h A) w c d) :
    Step false A w (headProject h c) (headProject h d) := by
  classical
  rcases hs with ⟨hh,a,ha,hd,hm,hb⟩
  change a ∈ (A.delta c.state (headView h (observe sense w c))).image
    (headAction (k := k)) at ha
  obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
  rw [head_observe_project] at ha'
  refine ⟨hh,a',ha',hd,?_,fun i => hb (headEmbed h i)⟩
  intro i
  have H := hm (headEmbed h i)
  change d.pos (headEmbed h i) = c.pos (headEmbed h i) +
    (headExtend m k false a'.2 (headEmbed h i)).toNat at H
  rw [head_extend_embed] at H
  exact H

private theorem head_initial_extend {α : Type} {m k q : ℕ}
    (h : m ≤ k) (A : Machine α m q) :
    headConfig (initial A) = initial (headMachine h A) := by
  have hp : headExtend m k 0 (fun _ => 0) = (fun _ => 0) := by
    funext i
    unfold headExtend
    split <;> rfl
  change Config.mk A.start (headExtend m k 0 (fun _ => 0)) =
    Config.mk A.start (fun _ => 0)
  rw [hp]

private theorem head_language {α : Type} {m k q : ℕ}
    (h : m ≤ k) (A : Machine α m q) (sense : Bool) :
    language sense (headMachine h A) = language false A := by
  ext w
  change Accepts sense (headMachine h A) w ↔ Accepts false A w
  constructor
  · rintro ⟨c,hr,ha⟩
    exact ⟨headProject h c,Relation.ReflTransGen.lift (headProject h)
      (head_step_project h A sense w) hr,ha⟩
  · rintro ⟨c,hr,ha⟩
    have hreach := Relation.ReflTransGen.lift (headConfig (k := k))
      (head_step_extend h A sense w) hr
    rw [head_initial_extend h A] at hreach
    exact ⟨headConfig c,hreach,ha⟩

private theorem head_deterministic {α : Type} {m k q : ℕ}
    (h : m ≤ k) (A : Machine α m q) (hd : Deterministic A) :
    Deterministic (headMachine h A) := by
  classical
  intro s v a b ha hb
  change a ∈ (A.delta s (headView h v)).image (headAction (k := k)) at ha
  change b ∈ (A.delta s (headView h v)).image (headAction (k := k)) at hb
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
  exact congrArg (headAction (k := k)) (hd s (headView h v) u t hu ht)

/-- A nonsensing language can use additional stationary heads and
can ignore all coincidence information if sensing is enabled. -/
theorem yr_nonsensing_r_extend {α : Type} {m k : ℕ} (h : m ≤ k)
    (sense : Bool) {L : Set (List α)} (hL : L ∈ R α m false) :
    L ∈ R α k sense := by
  obtain ⟨q,A,hA⟩ := hL
  exact ⟨q,headMachine h A,(head_language h A sense).trans hA⟩

/-- The same construction preserves deterministic transition tables. -/
theorem yr_nonsensing_rd_extend {α : Type} {m k : ℕ} (h : m ≤ k)
    (sense : Bool) {L : Set (List α)} (hL : L ∈ RD α m false) :
    L ∈ RD α k sense := by
  obtain ⟨q,A,hd,hA⟩ := hL
  exact ⟨q,headMachine h A,head_deterministic h A hd,(head_language h A sense).trans hA⟩

/-- C2 follows from Theorem 2 using the same fixed alphabet for both
sensing flags and padding its two-head witness. -/
theorem c2Statement_of_theorem2 : yrTheorem2Statement → c2Statement := by
  intro ht k hk sense
  obtain ⟨hu,hl⟩ := ht k (by omega)
  apply (Set.ssubset_iff_of_subset (yr_rd_subset_r Sigma3 k sense)).mpr
  refine ⟨yrLangComplement k,yr_nonsensing_r_extend hk sense hu,?_⟩
  cases sense with
  | false =>
      intro hd
      exact hl (yr_nonsensing_rd_extend le_rfl true hd)
  | true => exact hl

end Agafonov.MultiheadLanguage

#print axioms Agafonov.MultiheadLanguage.yr_fields_regular
#print axioms Agafonov.MultiheadLanguage.yrTheorem2_lower
#print axioms Agafonov.MultiheadLanguage.yr_mismatch_inter_fields
#print axioms Agafonov.MultiheadLanguage.yrTheorem3_lower
#print axioms Agafonov.MultiheadLanguage.yr_nonsensing_r_extend
#print axioms Agafonov.MultiheadLanguage.yr_nonsensing_rd_extend
#print axioms Agafonov.MultiheadLanguage.c2Statement_of_theorem2
