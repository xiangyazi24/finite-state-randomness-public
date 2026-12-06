module
public import Agafonov.YaoRivest.ConsequenceUpper
public import Agafonov.YaoRivest.ClosureRegular
public import Mathlib.Tactic.FinCases
@[expose] public section

/-!
# The three-head mismatch language

Yao and Rivest, *k+1 heads are better than k*, J. ACM 25 (1978),
Theorem 3 (upper direction). Two heads choose a field; the scanning
head relays each remaining separator to a third head. The third
head thereby reaches the reflected field, including empty fields.
Only the proof uses numerical field indices. The finite controller
has six states and never senses coincidence.
-/

namespace Agafonov.MultiheadLanguage

private abbrev MMFields := List (List Sigma3)
private abbrev MMLen (fs : MMFields) (i : ℕ) := (yrField fs i).length
private def mmAddr (fs : MMFields) (i d : ℕ) : ℕ := yrFieldStart fs i + d

private def mmBit (a : Option Sigma3) : Prop := a ≠ none ∧ a ≠ some sep
private def mmNorm (a : Option Sigma3) : Option Sigma3 :=
  if a = some sep then none else a

private theorem mm_zero (fs : MMFields) : mmAddr fs 0 0 = 0 := by
  cases fs <;> rfl

private theorem mm_next (fs : MMFields) (i : ℕ) (hi : i < fs.length) :
    mmAddr fs i (MMLen fs i) + 1 = mmAddr fs (i+1) 0 :=
  (yr_start_next fs i hi).symm

private theorem mm_field_opt (fs : MMFields) (i : ℕ) (hi : i < fs.length) :
    fs[i]? = some (yrField fs i) := by
  rw [show yrField fs i = fs[i] by simp [yrField, hi], getElem?_pos fs i hi]

private theorem mm_end_read (fs : MMFields) (i : ℕ) (hi : i < fs.length) :
    (yrTape fs)[mmAddr fs i (MMLen fs i)]? =
      (if i+1 < fs.length then some sep else none) :=
  (yr_field_cells fs i hi).2

private theorem mm_bit_at (fs : MMFields) (hc : yrClean fs)
    (i : ℕ) (hi : i < fs.length) (d : ℕ) (hd : d < MMLen fs i) :
    mmBit (yrTape fs)[mmAddr fs i d]? := by
  have hx := getElem?_pos (yrField fs i) d hd
  have he : (yrTape fs)[mmAddr fs i d]? = some (yrField fs i)[d] :=
    ((yr_field_cells fs i hi).1 d hd).trans hx
  rw [he]
  refine ⟨by simp, ?_⟩
  intro hs
  have hletter := Option.some.inj hs
  apply hc (yrField fs i) (List.mem_iff_getElem?.2 ⟨i, mm_field_opt fs i hi⟩)
  exact List.mem_iff_getElem?.2 ⟨d, hx.trans (congrArg some hletter)⟩

private theorem mm_bit_iff (fs : MMFields) (hc : yrClean fs)
    (i : ℕ) (hi : i < fs.length) (d : ℕ) (hd : d ≤ MMLen fs i) :
    mmBit (yrTape fs)[mmAddr fs i d]? ↔ d < MMLen fs i := by
  constructor
  · intro h
    by_contra hlt
    have he : d = MMLen fs i := by omega
    rw [he, mm_end_read fs i hi] at h
    by_cases hn : i+1 < fs.length
    · rw [ite_eq_left hn] at h
      exact h.2 rfl
    · rw [ite_eq_right hn] at h
      exact h.1 rfl
  · exact mm_bit_at fs hc i hi d

private theorem mm_sep_iff (fs : MMFields) (hc : yrClean fs)
    (i : ℕ) (hi : i < fs.length) (d : ℕ) (hd : d ≤ MMLen fs i) :
    (yrTape fs)[mmAddr fs i d]? = some sep ↔
      d = MMLen fs i ∧ i+1 < fs.length := by
  constructor
  · intro hs
    have he : d = MMLen fs i := by
      by_contra hn
      exact (mm_bit_at fs hc i hi d (by omega)).2 hs
    rw [he, mm_end_read fs i hi] at hs
    refine ⟨he, ?_⟩
    by_contra hn
    rw [ite_eq_right hn] at hs
    cases hs
  · rintro ⟨rfl, hn⟩
    rw [mm_end_read fs i hi, ite_eq_left hn]

private theorem mm_none_iff (fs : MMFields) (hc : yrClean fs)
    (i : ℕ) (hi : i < fs.length) (d : ℕ) (hd : d ≤ MMLen fs i) :
    (yrTape fs)[mmAddr fs i d]? = none ↔
      d = MMLen fs i ∧ i+1 = fs.length := by
  constructor
  · intro hs
    have he : d = MMLen fs i := by
      by_contra hn
      exact (mm_bit_at fs hc i hi d (by omega)).1 hs
    rw [he, mm_end_read fs i hi] at hs
    refine ⟨he, ?_⟩
    by_contra hn
    have hn' : i+1 < fs.length := by omega
    rw [ite_eq_left hn'] at hs
    cases hs
  · rintro ⟨rfl, hn⟩
    rw [mm_end_read fs i hi, ite_eq_right (by omega : ¬ i+1 < fs.length)]

private theorem mm_norm_read (fs : MMFields) (hc : yrClean fs)
    (i : ℕ) (hi : i < fs.length) (d : ℕ) (hd : d ≤ MMLen fs i) :
    mmNorm (yrTape fs)[mmAddr fs i d]? = (yrField fs i)[d]? := by
  by_cases hlt : d < MMLen fs i
  · have hn := (mm_bit_at fs hc i hi d hlt).2
    unfold mmNorm
    rw [ite_eq_right hn]
    exact (yr_field_cells fs i hi).1 d hlt
  · have he : d = MMLen fs i := by omega
    subst d
    rw [mm_end_read fs i hi, getElem?_neg (yrField fs i) _ (by omega)]
    by_cases hn : i+1 < fs.length <;> simp [hn, mmNorm]

private theorem mm_bound (fs : MMFields) (hc : yrClean fs)
    (i : ℕ) (hi : i < fs.length) (d : ℕ) (hd : d ≤ MMLen fs i) :
    mmAddr fs i d ≤ (yrTape fs).length := by
  cases d with
  | zero =>
    cases i with
    | zero => simp only [mm_zero, Nat.zero_le]
    | succ i =>
      have hi' : i < fs.length := by omega
      have he : (yrTape fs)[mmAddr fs i (MMLen fs i)]? = some sep :=
        (mm_end_read fs i hi').trans (ite_eq_left hi)
      have hb := (List.getElem?_eq_some_iff.mp he).choose
      rw [← mm_next fs i hi']
      omega
  | succ d =>
    have hbit := (mm_bit_at fs hc i hi d (by omega : d < MMLen fs i)).1
    have hlt : mmAddr fs i d < (yrTape fs).length := by
      by_contra hn
      exact hbit (List.getElem?_eq_none_iff.mpr (by omega))
    exact Nat.succ_le_of_lt hlt

private def mmTriple {α : Type} (a b c : α) : Fin 3 → α :=
  fun j => if j = 0 then a else if j = 1 then b else c

private theorem mm_update {p r : Fin 3 → ℕ} {m : Fin 3 → Bool}
    (h : ∀ j, r j = p j + (m j).toNat) :
    r = mmTriple (p 0 + (m 0).toNat) (p 1 + (m 1).toNat)
      (p 2 + (m 2).toNat) := by
  funext j
  fin_cases j
  · exact h 0
  · exact h 1
  · exact h 2

private abbrev MMCfg := C1Configuration (Fin 6) 3
private def mmCfg (s : Fin 6) (a b c : ℕ) : MMCfg := (s, mmTriple a b c)

-- 0: choose at a field start; 1: seek the next start;
-- 2: scan the first head; 3: relay a separator to the third head;
-- 4: compare the selected fields; 5: accept.
private inductive MMAction (v : View Sigma3 3) :
    Fin 6 → Fin 6 → (Fin 3 → Bool) → Prop
  | choose : MMAction v 0 2 (mmTriple false false false)
  | skip : MMAction v 0 1 (mmTriple false false false)
  | seekBit (h : mmBit (v.letters 0)) :
      MMAction v 1 1 (mmTriple true true false)
  | seekSep (h : v.letters 0 = some sep) :
      MMAction v 1 0 (mmTriple true true false)
  | scanBit (h : mmBit (v.letters 0)) :
      MMAction v 2 2 (mmTriple true false false)
  | scanSep (h : v.letters 0 = some sep) :
      MMAction v 2 3 (mmTriple true false false)
  | scanEnd (h : v.letters 0 = none) :
      MMAction v 2 4 (mmTriple false false false)
  | relayBit (h : mmBit (v.letters 2)) :
      MMAction v 3 3 (mmTriple false false true)
  | relaySep (h : v.letters 2 = some sep) :
      MMAction v 3 2 (mmTriple false false true)
  | compareBit (h : mmBit (v.letters 1)) (h' : mmBit (v.letters 2)) :
      MMAction v 4 4 (mmTriple false true true)
  | mismatch (h : mmNorm (v.letters 1) ≠ mmNorm (v.letters 2)) :
      MMAction v 4 5 (mmTriple false false false)

private def mmControl : C1Control Sigma3 (Fin 6) 3 where
  start := 0
  halt := fun s => if s = 5 then some true else none
  action := fun s v t m => MMAction v s t m

private abbrev MMReach (fs : MMFields) := C1Reach mmControl false (yrTape fs)

private def mmMirror (fs : MMFields) : Prop :=
  ∃ i j : ℕ, i+j+1 = fs.length ∧ yrField fs i ≠ yrField fs j

/-- Theorem 3: the scanned field index is the selected index plus
the number of relayed separators. These indices are ghost variables. -/
private def mmInvariant (fs : MMFields) (c : MMCfg) : Prop :=
  match c.1.val with
  | 0 => ∃ i, i < fs.length ∧
      c.2 = mmTriple (mmAddr fs i 0) (mmAddr fs i 0) (mmAddr fs 0 0)
  | 1 => ∃ i d, i < fs.length ∧ d ≤ MMLen fs i ∧
      c.2 = mmTriple (mmAddr fs i d) (mmAddr fs i d) (mmAddr fs 0 0)
  | 2 => ∃ i j d, i+j < fs.length ∧ d ≤ MMLen fs (i+j) ∧
      c.2 = mmTriple (mmAddr fs (i+j) d) (mmAddr fs i 0) (mmAddr fs j 0)
  | 3 => ∃ i j d, i+j+1 < fs.length ∧ d ≤ MMLen fs j ∧
      c.2 = mmTriple (mmAddr fs (i+j+1) 0) (mmAddr fs i 0) (mmAddr fs j d)
  | 4 => ∃ i j a d, i+j+1 = fs.length ∧ d ≤ MMLen fs i ∧ d ≤ MMLen fs j ∧
      c.2 = mmTriple a (mmAddr fs i d) (mmAddr fs j d)
  | _ => mmMirror fs

private theorem mm_initial (fs : MMFields) :
    c1Start mmControl = mmCfg 0 (mmAddr fs 0 0) (mmAddr fs 0 0) (mmAddr fs 0 0) := by
  have hp : (fun _ : Fin 3 => (0 : ℕ)) = mmTriple 0 0 0 := by
    funext i
    fin_cases i <;> rfl
  change ((0 : Fin 6), (fun _ : Fin 3 => (0 : ℕ))) = _
  unfold mmCfg
  rw [mm_zero, hp]

private theorem mm_invariant_step (fs : MMFields) (hc : yrClean fs)
    {c e : MMCfg} (hi : mmInvariant fs c)
    (hs : C1Step mmControl false (yrTape fs) c e) : mmInvariant fs e := by
  rcases c with ⟨s,p⟩
  rcases e with ⟨t,r⟩
  obtain ⟨_,m,ha,hm,_⟩ := hs
  change MMAction (c1View false (yrTape fs) p) s t m at ha
  change ∀ l : Fin 3, r l = p l + (m l).toNat at hm
  cases ha with
  | choose =>
    obtain ⟨i,hi,hp⟩ := hi
    change p = _ at hp
    subst p
    have hr := mm_update hm
    exact ⟨i,0,0,hi,Nat.zero_le _,hr⟩
  | skip =>
    obtain ⟨i,hi,hp⟩ := hi
    change p = _ at hp
    subst p
    have hr := mm_update hm
    exact ⟨i,0,hi,Nat.zero_le _,hr⟩
  | seekBit hg =>
    obtain ⟨i,d,hi,hd,hp⟩ := hi
    change p = _ at hp
    subst p
    change mmBit (yrTape fs)[mmAddr fs i d]? at hg
    have hlt := (mm_bit_iff fs hc i hi d hd).mp hg
    have hr := mm_update hm
    exact ⟨i,d+1,hi,Nat.succ_le_of_lt hlt,hr⟩
  | seekSep hg =>
    obtain ⟨i,d,hi,hd,hp⟩ := hi
    change p = _ at hp
    subst p
    change (yrTape fs)[mmAddr fs i d]? = some sep at hg
    obtain ⟨hde,hn⟩ := (mm_sep_iff fs hc i hi d hd).mp hg
    subst d
    have hr := mm_update hm
    change r = mmTriple (mmAddr fs i (MMLen fs i)+1)
      (mmAddr fs i (MMLen fs i)+1) (mmAddr fs 0 0) at hr
    rw [mm_next fs i hi] at hr
    exact ⟨i+1,hn,hr⟩
  | scanBit hg =>
    obtain ⟨i,j,d,hij,hd,hp⟩ := hi
    change p = _ at hp
    subst p
    change mmBit (yrTape fs)[mmAddr fs (i+j) d]? at hg
    have hlt := (mm_bit_iff fs hc (i+j) hij d hd).mp hg
    have hr := mm_update hm
    exact ⟨i,j,d+1,hij,Nat.succ_le_of_lt hlt,hr⟩
  | scanSep hg =>
    obtain ⟨i,j,d,hij,hd,hp⟩ := hi
    change p = _ at hp
    subst p
    change (yrTape fs)[mmAddr fs (i+j) d]? = some sep at hg
    obtain ⟨hde,hn⟩ := (mm_sep_iff fs hc (i+j) hij d hd).mp hg
    subst d
    have hr := mm_update hm
    change r = mmTriple (mmAddr fs (i+j) (MMLen fs (i+j))+1)
      (mmAddr fs i 0) (mmAddr fs j 0) at hr
    rw [mm_next fs (i+j) hij] at hr
    exact ⟨i,j,0,hn,Nat.zero_le _,hr⟩
  | scanEnd hg =>
    obtain ⟨i,j,d,hij,hd,hp⟩ := hi
    change p = _ at hp
    subst p
    change (yrTape fs)[mmAddr fs (i+j) d]? = none at hg
    have hn := ((mm_none_iff fs hc (i+j) hij d hd).mp hg).2
    have hr := mm_update hm
    exact ⟨i,j,mmAddr fs (i+j) d,0,hn,Nat.zero_le _,Nat.zero_le _,hr⟩
  | relayBit hg =>
    obtain ⟨i,j,d,hij,hd,hp⟩ := hi
    change p = _ at hp
    subst p
    have hj : j < fs.length := by omega
    change mmBit (yrTape fs)[mmAddr fs j d]? at hg
    have hlt := (mm_bit_iff fs hc j hj d hd).mp hg
    have hr := mm_update hm
    exact ⟨i,j,d+1,hij,Nat.succ_le_of_lt hlt,hr⟩
  | relaySep hg =>
    obtain ⟨i,j,d,hij,hd,hp⟩ := hi
    change p = _ at hp
    subst p
    have hj : j < fs.length := by omega
    change (yrTape fs)[mmAddr fs j d]? = some sep at hg
    obtain ⟨hde,_⟩ := (mm_sep_iff fs hc j hj d hd).mp hg
    subst d
    have hr := mm_update hm
    change r = mmTriple (mmAddr fs (i+j+1) 0)
      (mmAddr fs i 0) (mmAddr fs j (MMLen fs j)+1) at hr
    rw [mm_next fs j hj] at hr
    exact ⟨i,j+1,0,hij,Nat.zero_le _,hr⟩
  | compareBit hg hg' =>
    obtain ⟨i,j,a,d,hn,hd,hd',hp⟩ := hi
    change p = _ at hp
    subst p
    have hi : i < fs.length := by omega
    have hj : j < fs.length := by omega
    change mmBit (yrTape fs)[mmAddr fs i d]? at hg
    change mmBit (yrTape fs)[mmAddr fs j d]? at hg'
    have hlt := (mm_bit_iff fs hc i hi d hd).mp hg
    have hlt' := (mm_bit_iff fs hc j hj d hd').mp hg'
    have hr := mm_update hm
    exact ⟨i,j,a,d+1,hn,Nat.succ_le_of_lt hlt,Nat.succ_le_of_lt hlt',hr⟩
  | mismatch hg =>
    obtain ⟨i,j,a,d,hn,hd,hd',hp⟩ := hi
    change p = _ at hp
    subst p
    have hi : i < fs.length := by omega
    have hj : j < fs.length := by omega
    change mmNorm (yrTape fs)[mmAddr fs i d]? ≠
      mmNorm (yrTape fs)[mmAddr fs j d]? at hg
    rw [mm_norm_read fs hc i hi d hd, mm_norm_read fs hc j hj d hd'] at hg
    exact ⟨i,j,hn,fun he => hg (congrArg (fun u : List Sigma3 => u[d]?) he)⟩

private theorem mm_sound (fs : MMFields) (hc : yrClean fs) (hf : 0 < fs.length)
    (h : C1Accepts mmControl false (yrTape fs)) : mmMirror fs := by
  obtain ⟨c,hr,hh⟩ := h
  have hi : mmInvariant fs c := by
    clear hh
    induction hr with
    | refl =>
      rw [mm_initial fs]
      exact ⟨0,hf,rfl⟩
    | tail _ hs ih => exact mm_invariant_step fs hc ih hs
  rcases c with ⟨s,p⟩
  have he : s = 5 := by
    by_contra hn
    change (if s = 5 then some true else none) = some true at hh
    rw [ite_eq_right hn] at hh
    cases hh
  subst s
  exact hi

/-! Completeness uses the same local rules, constructing finite
runs by induction over the actual field lengths and separator counts. -/

private theorem mm_emit {w : List Sigma3} {s t : Fin 6} {a b c : ℕ}
    {m : Fin 3 → Bool} (hs : s ≠ 5)
    (ha : MMAction (c1View false w (mmTriple a b c)) s t m)
    (hb : a + (m 0).toNat ≤ w.length ∧ b + (m 1).toNat ≤ w.length ∧
      c + (m 2).toNat ≤ w.length) :
    C1Step mmControl false w (mmCfg s a b c)
      (mmCfg t (a + (m 0).toNat) (b + (m 1).toNat) (c + (m 2).toNat)) := by
  refine ⟨?_,m,ha,?_,?_⟩
  · change (if s = 5 then some true else none) = none
    exact ite_eq_right hs
  · intro i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · exact hb.1
    · exact hb.2.1
    · exact hb.2.2

private theorem mm_walk (fs : MMFields) (c : ℕ → MMCfg) (n : ℕ)
    (h : ∀ d < n, C1Step mmControl false (yrTape fs) (c d) (c (d+1))) :
    MMReach fs (c 0) (c n) := by
  induction n with
  | zero => exact Relation.ReflTransGen.refl
  | succ n ih =>
    exact (ih (fun d hd => h d (by omega))).tail (h n (by omega))

private theorem mm_guess_next (fs : MMFields) (hc : yrClean fs)
    (i : ℕ) (hn : i+1 < fs.length) :
    MMReach fs (mmCfg 0 (mmAddr fs i 0) (mmAddr fs i 0) (mmAddr fs 0 0))
      (mmCfg 0 (mmAddr fs (i+1) 0) (mmAddr fs (i+1) 0) (mmAddr fs 0 0)) := by
  have hi : i < fs.length := by omega
  have hb := mm_bound fs hc i hi 0 (Nat.zero_le _)
  have hz := mm_bound fs hc 0 (by omega) 0 (Nat.zero_le _)
  have hs : C1Step mmControl false (yrTape fs)
      (mmCfg 0 (mmAddr fs i 0) (mmAddr fs i 0) (mmAddr fs 0 0))
      (mmCfg 1 (mmAddr fs i 0) (mmAddr fs i 0) (mmAddr fs 0 0)) :=
    mm_emit (m := mmTriple false false false) (by decide) MMAction.skip ⟨hb,hb,hz⟩
  have hw := mm_walk fs
    (fun d => mmCfg 1 (mmAddr fs i d) (mmAddr fs i d) (mmAddr fs 0 0))
    (MMLen fs i) (by
      intro d hd
      have he := mm_bound fs hc i hi (d+1) (by omega)
      exact mm_emit (m := mmTriple true true false) (by decide)
        (MMAction.seekBit (mm_bit_at fs hc i hi d hd)) ⟨he,he,hz⟩)
  have hnext := mm_bound fs hc (i+1) hn 0 (Nat.zero_le _)
  have hnext' : mmAddr fs i (MMLen fs i)+1 ≤ (yrTape fs).length :=
    (mm_next fs i hi).le.trans hnext
  have ht : C1Step mmControl false (yrTape fs)
      (mmCfg 1 (mmAddr fs i (MMLen fs i)) (mmAddr fs i (MMLen fs i)) (mmAddr fs 0 0))
      (mmCfg 0 (mmAddr fs i (MMLen fs i)+1) (mmAddr fs i (MMLen fs i)+1) (mmAddr fs 0 0)) :=
    mm_emit (m := mmTriple true true false) (by decide)
      (MMAction.seekSep ((mm_end_read fs i hi).trans (ite_eq_left hn))) ⟨hnext',hnext',hz⟩
  rw [mm_next fs i hi] at ht
  exact (hw.head hs).tail ht

private theorem mm_guess_reaches (fs : MMFields) (hc : yrClean fs)
    (i : ℕ) (hi : i < fs.length) :
    MMReach fs (c1Start mmControl)
      (mmCfg 0 (mmAddr fs i 0) (mmAddr fs i 0) (mmAddr fs 0 0)) := by
  induction i with
  | zero =>
    rw [mm_initial fs]
  | succ i ih =>
    exact (ih (by omega)).trans (mm_guess_next fs hc i hi)

private theorem mm_scan_field (fs : MMFields) (hc : yrClean fs)
    (i j : ℕ) (hij : i+j < fs.length) :
    MMReach fs (mmCfg 2 (mmAddr fs (i+j) 0) (mmAddr fs i 0) (mmAddr fs j 0))
      (mmCfg 2 (mmAddr fs (i+j) (MMLen fs (i+j))) (mmAddr fs i 0) (mmAddr fs j 0)) := by
  have hi : i < fs.length := by omega
  have hj : j < fs.length := by omega
  have hb := mm_bound fs hc i hi 0 (Nat.zero_le _)
  have hz := mm_bound fs hc j hj 0 (Nat.zero_le _)
  refine mm_walk fs
    (fun d => mmCfg 2 (mmAddr fs (i+j) d) (mmAddr fs i 0) (mmAddr fs j 0))
    (MMLen fs (i+j)) ?_
  intro d hd
  have he := mm_bound fs hc (i+j) hij (d+1) (by omega)
  exact mm_emit (m := mmTriple true false false) (by decide)
    (MMAction.scanBit (mm_bit_at fs hc (i+j) hij d hd)) ⟨he,hb,hz⟩

private theorem mm_relay_advance (fs : MMFields) (hc : yrClean fs)
    (i j : ℕ) (hn : i+j+1 < fs.length) :
    MMReach fs (mmCfg 2 (mmAddr fs (i+j) 0) (mmAddr fs i 0) (mmAddr fs j 0))
      (mmCfg 2 (mmAddr fs (i+j+1) 0) (mmAddr fs i 0) (mmAddr fs (j+1) 0)) := by
  have hij : i+j < fs.length := by omega
  have hi : i < fs.length := by omega
  have hj : j < fs.length := by omega
  have hj' : j+1 < fs.length := by omega
  have hb := mm_bound fs hc i hi 0 (Nat.zero_le _)
  have hz := mm_bound fs hc j hj 0 (Nat.zero_le _)
  have ha := mm_bound fs hc (i+j+1) hn 0 (Nat.zero_le _)
  have ha' : mmAddr fs (i+j) (MMLen fs (i+j))+1 ≤ (yrTape fs).length :=
    (mm_next fs (i+j) hij).le.trans ha
  have hs : C1Step mmControl false (yrTape fs)
      (mmCfg 2 (mmAddr fs (i+j) (MMLen fs (i+j))) (mmAddr fs i 0) (mmAddr fs j 0))
      (mmCfg 3 (mmAddr fs (i+j) (MMLen fs (i+j))+1) (mmAddr fs i 0) (mmAddr fs j 0)) :=
    mm_emit (m := mmTriple true false false) (by decide)
      (MMAction.scanSep ((mm_end_read fs (i+j) hij).trans (ite_eq_left hn))) ⟨ha',hb,hz⟩
  rw [mm_next fs (i+j) hij] at hs
  have hw := mm_walk fs
    (fun d => mmCfg 3 (mmAddr fs (i+j+1) 0) (mmAddr fs i 0) (mmAddr fs j d))
    (MMLen fs j) (by
      intro d hd
      have he := mm_bound fs hc j hj (d+1) (by omega)
      exact mm_emit (m := mmTriple false false true) (by decide)
        (MMAction.relayBit (mm_bit_at fs hc j hj d hd)) ⟨ha,hb,he⟩)
  have hz' := mm_bound fs hc (j+1) hj' 0 (Nat.zero_le _)
  have hz'' : mmAddr fs j (MMLen fs j)+1 ≤ (yrTape fs).length :=
    (mm_next fs j hj).le.trans hz'
  have ht : C1Step mmControl false (yrTape fs)
      (mmCfg 3 (mmAddr fs (i+j+1) 0) (mmAddr fs i 0) (mmAddr fs j (MMLen fs j)))
      (mmCfg 2 (mmAddr fs (i+j+1) 0) (mmAddr fs i 0) (mmAddr fs j (MMLen fs j)+1)) :=
    mm_emit (m := mmTriple false false true) (by decide)
      (MMAction.relaySep ((mm_end_read fs j hj).trans (ite_eq_left hj'))) ⟨ha,hb,hz''⟩
  rw [mm_next fs j hj] at ht
  exact (((mm_scan_field fs hc i j hij).tail hs).trans hw).tail ht

private theorem mm_relay_reaches (fs : MMFields) (hc : yrClean fs)
    (i j : ℕ) (hij : i+j < fs.length) :
    MMReach fs (mmCfg 2 (mmAddr fs i 0) (mmAddr fs i 0) (mmAddr fs 0 0))
      (mmCfg 2 (mmAddr fs (i+j) 0) (mmAddr fs i 0) (mmAddr fs j 0)) := by
  induction j with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih =>
    exact (ih (by omega)).trans (mm_relay_advance fs hc i j hij)

/-- Unequal finite words have a differing cell at or before both
ends. A length mismatch is observed at the shorter word's end. -/
private theorem mm_diff_index (u v : List Sigma3) (hne : u ≠ v) :
    ∃ d, d ≤ u.length ∧ d ≤ v.length ∧ u[d]? ≠ v[d]? := by
  classical
  by_cases hlt : u.length < v.length
  · refine ⟨u.length,le_rfl,hlt.le,?_⟩
    intro he
    rw [getElem?_neg u _ (by omega), getElem?_pos v _ hlt] at he
    cases he
  · by_cases hgt : v.length < u.length
    · refine ⟨v.length,hgt.le,le_rfl,?_⟩
      intro he
      rw [getElem?_pos u _ hgt, getElem?_neg v _ (by omega)] at he
      cases he
    · have hex : ∃ d : ℕ, u[d]? ≠ v[d]? := by
        by_contra h
        apply hne
        apply List.ext_getElem?
        intro d
        by_contra hd
        exact h ⟨d,hd⟩
      obtain ⟨d,hd⟩ := hex
      have hdu : d < u.length := by
        by_contra h
        exact hd ((getElem?_neg u d (by omega)).trans (getElem?_neg v d (by omega)).symm)
      exact ⟨d,hdu.le,by omega,hd⟩

private theorem mm_compare_accept (fs : MMFields) (hc : yrClean fs)
    (i j a : ℕ) (hi : i < fs.length) (hj : j < fs.length)
    (ha : a ≤ (yrTape fs).length) (hne : yrField fs i ≠ yrField fs j) :
    ∃ p, MMReach fs (mmCfg 4 a (mmAddr fs i 0) (mmAddr fs j 0)) (5,p) := by
  obtain ⟨d,hd,hd',hne'⟩ := mm_diff_index (yrField fs i) (yrField fs j) hne
  have hw := mm_walk fs
    (fun e => mmCfg 4 a (mmAddr fs i e) (mmAddr fs j e)) d (by
      intro e he
      have hei : e < MMLen fs i := Nat.lt_of_lt_of_le he hd
      have hej : e < MMLen fs j := Nat.lt_of_lt_of_le he hd'
      have hb := mm_bound fs hc i hi (e+1) (Nat.succ_le_of_lt hei)
      have hz := mm_bound fs hc j hj (e+1) (Nat.succ_le_of_lt hej)
      exact mm_emit (m := mmTriple false true true) (by decide)
        (MMAction.compareBit (mm_bit_at fs hc i hi e hei)
          (mm_bit_at fs hc j hj e hej)) ⟨ha,hb,hz⟩)
  have hg : mmNorm (yrTape fs)[mmAddr fs i d]? ≠ mmNorm (yrTape fs)[mmAddr fs j d]? := by
    rw [mm_norm_read fs hc i hi d hd, mm_norm_read fs hc j hj d hd']
    exact hne'
  have hs : C1Step mmControl false (yrTape fs)
      (mmCfg 4 a (mmAddr fs i d) (mmAddr fs j d))
      (mmCfg 5 a (mmAddr fs i d) (mmAddr fs j d)) :=
    mm_emit (m := mmTriple false false false) (by decide) (MMAction.mismatch hg)
      ⟨ha,mm_bound fs hc i hi d hd,mm_bound fs hc j hj d hd'⟩
  exact ⟨_,hw.tail hs⟩

private theorem mm_complete (fs : MMFields) (hc : yrClean fs)
    (h : mmMirror fs) : C1Accepts mmControl false (yrTape fs) := by
  obtain ⟨i,j,hn,hne⟩ := h
  have hi : i < fs.length := by omega
  have hj : j < fs.length := by omega
  have hij : i+j < fs.length := by omega
  have hb := mm_bound fs hc i hi 0 (Nat.zero_le _)
  have hz := mm_bound fs hc 0 (by omega) 0 (Nat.zero_le _)
  have hs : C1Step mmControl false (yrTape fs)
      (mmCfg 0 (mmAddr fs i 0) (mmAddr fs i 0) (mmAddr fs 0 0))
      (mmCfg 2 (mmAddr fs i 0) (mmAddr fs i 0) (mmAddr fs 0 0)) :=
    mm_emit (m := mmTriple false false false) (by decide) MMAction.choose ⟨hb,hb,hz⟩
  let a := mmAddr fs (i+j) (MMLen fs (i+j))
  have ha : a ≤ (yrTape fs).length := mm_bound fs hc (i+j) hij _ le_rfl
  have hs' : C1Step mmControl false (yrTape fs)
      (mmCfg 2 a (mmAddr fs i 0) (mmAddr fs j 0))
      (mmCfg 4 a (mmAddr fs i 0) (mmAddr fs j 0)) :=
    mm_emit (m := mmTriple false false false) (by decide)
      (MMAction.scanEnd ((mm_end_read fs (i+j) hij).trans (ite_eq_right (by omega))))
      ⟨ha,hb,mm_bound fs hc j hj 0 (Nat.zero_le _)⟩
  obtain ⟨p,hp⟩ := mm_compare_accept fs hc i j a hi hj ha hne
  have hr := (((mm_guess_reaches fs hc i hi).tail hs).trans
    (mm_relay_reaches fs hc i j hij)).trans (mm_scan_field fs hc i j hij)
  exact ⟨(5,p),(hr.tail hs').trans hp,rfl⟩

private theorem mm_language_spec (w : List Sigma3) :
    w ∈ language false (c1Machine mmControl) ↔ mmMirror (w.splitOn sep) := by
  change Accepts false (c1Machine mmControl) w ↔ _
  rw [c1_accepts_iff]
  let fs := w.splitOn sep
  have hc : yrClean fs := yr_split_clean w
  have hf : 0 < fs.length := List.length_pos_iff.mpr (List.splitOn_ne_nil sep w)
  have hw : yrTape fs = w := List.intercalate_splitOn sep
  change C1Accepts mmControl false w ↔ mmMirror fs
  rw [← hw]
  exact ⟨mm_sound fs hc hf,mm_complete fs hc⟩

/-! The fixed tests below are definitionally the private programs
under the public Theorem 2 specifications. The variable-count
recognizer does not store or execute these programs. -/

private def mmPairProgram (i j : ℕ) : List (Instr 2) :=
  (List.replicate i (.skipField 0) ++ List.replicate j (.skipField 1)) ++ [.compare 0 1]

private def mmCountProgram (m : ℕ) : List (Instr 2) :=
  mmPairProgram m m ++ [.atEnd 0]

private def mmTestProgram (b : ℕ) (r : Fin (b+1)) : List (Instr 2) :=
  if r.val = 0 then mmCountProgram (2*b-1)
  else mmPairProgram (r.val-1) (2*b-1-(r.val-1))

private theorem mm_mirror_on_fields (w : List Sigma3) (b : ℕ) (hb : 1 ≤ b)
    (hn : (w.splitOn sep).length = 2*b) :
    mmMirror (w.splitOn sep) ↔ w ∉ langPal b := by
  classical
  have htests : (∀ r : Fin (b+1), ProgAccepts (mmTestProgram b r) w) ↔ w ∈ langPal b :=
    yr_test_programs_iff b hb w
  constructor
  · rintro ⟨i,j,hij,hne⟩ hp
    have ht := htests.mpr hp
    have heq (l : ℕ) (hl : l < b) :
        yrField (w.splitOn sep) l = yrField (w.splitOn sep) (2*b-1-l) := by
      let r : Fin (b+1) := ⟨l+1,by omega⟩
      have hr := ht r
      change ProgAccepts (if l+1 = 0 then mmCountProgram (2*b-1)
        else mmPairProgram (l+1-1) (2*b-1-(l+1-1))) w at hr
      rw [ite_eq_right (by omega : l+1 ≠ 0), Nat.add_sub_cancel] at hr
      have hs : ProgAccepts (mmPairProgram l (2*b-1-l)) w ↔
          l < (w.splitOn sep).length ∧ 2*b-1-l < (w.splitOn sep).length ∧
          yrField (w.splitOn sep) l = yrField (w.splitOn sep) (2*b-1-l) :=
        yr_pair_program_spec w l (2*b-1-l)
      exact (hs.mp hr).2.2
    by_cases hi : i < b
    · have he := heq i hi
      rw [show 2*b-1-i = j by omega] at he
      exact hne he
    · have he := heq j (by omega)
      rw [show 2*b-1-j = i by omega] at he
      exact hne he.symm
  · intro h
    by_contra hm
    apply h
    apply htests.mp
    intro r
    by_cases hr : r.val = 0
    · rw [mmTestProgram, ite_eq_left hr]
      have hs : ProgAccepts (mmCountProgram (2*b-1)) w ↔
          (w.splitOn sep).length = (2*b-1)+1 := yr_count_program_spec w (2*b-1)
      exact hs.mpr (by omega)
    · rw [mmTestProgram, ite_eq_right hr]
      have hrv := r.isLt
      let i := r.val-1
      let j := 2*b-1-i
      have hi : i < b := by change r.val-1 < b; omega
      have hij : i+j+1 = (w.splitOn sep).length := by
        change i+(2*b-1-i)+1 = _
        omega
      have he : yrField (w.splitOn sep) i = yrField (w.splitOn sep) j := by
        by_contra hne
        exact hm ⟨i,j,hij,hne⟩
      have hs : ProgAccepts (mmPairProgram i j) w ↔
          i < (w.splitOn sep).length ∧ j < (w.splitOn sep).length ∧
          yrField (w.splitOn sep) i = yrField (w.splitOn sep) j :=
        yr_pair_program_spec w i j
      exact hs.mpr ⟨by omega,by omega,he⟩

/-! The syntax check is a two-state DFA: all letters are already in
the three-letter alphabet, so precisely odd separator parity is needed.
The split convention always gives at least one field. -/

private def mmEven : Set (List Sigma3) :=
  {w | (w.splitOn sep).length % 2 = 0}

private def mmParityDFA : DFA Sigma3 Bool where
  start := false
  step := fun s a => if a = sep then !s else s
  accept := {s | s = true}

private theorem mm_split_cons (a : Sigma3) (w : List Sigma3) :
    ((a :: w).splitOn sep).length =
      (w.splitOn sep).length + (if a = sep then 1 else 0) := by
  rw [List.splitOn_cons_eq_ite_modifyHead]
  by_cases ha : a = sep
  · simp [ha]
  · obtain ⟨v,vs,hv⟩ := List.exists_cons_of_ne_nil (List.splitOn_ne_nil sep w)
    have hb : ¬ ((a == sep) = true) := fun h => ha (beq_iff_eq.mp h)
    rw [ite_eq_right hb, ite_eq_right ha, hv]
    simp [List.modifyHead]

private theorem mm_parity_eval (w : List Sigma3) (s : Bool) :
    mmParityDFA.evalFrom s w = true ↔
      (w.splitOn sep).length % 2 = (if s then 1 else 0) := by
  induction w generalizing s with
  | nil => cases s <;> simp [DFA.evalFrom_nil, List.splitOn_nil]
  | cons a w ih =>
    rw [DFA.evalFrom_cons, mm_split_cons]
    change mmParityDFA.evalFrom (if a = sep then !s else s) w = true ↔ _
    by_cases ha : a = sep
    · simp only [ite_eq_left ha, ih]
      cases s <;> simp <;> omega
    · simp [ha, ih]

private theorem mm_even_regular : Language.IsRegular (show Language Sigma3 from mmEven) := by
  refine ⟨Bool,inferInstance,mmParityDFA,?_⟩
  ext w
  change mmParityDFA.evalFrom false w = true ↔ (w.splitOn sep).length % 2 = 0
  exact mm_parity_eval w false

/-- Yao and Rivest (1978), Theorem 3, upper direction. One six-state
nondeterministic control recognizes reflected-field inequality;
intersection with the parity DFA gives exactly the stated language.
The finite-union premise is not needed since both mismatch types
are handled by a single local test. -/
theorem yrLangMismatch_upper_holds (hI : c1IntersectionRegularStatement)
    (_hU : c1UnionStatement) : yrLangMismatch ∈ R Sigma3 3 false := by
  let L := language false (c1Machine mmControl)
  have hL : L ∈ R Sigma3 3 false := ⟨_,c1Machine mmControl,rfl⟩
  have hmem := (hI Sigma3 inferInstance 3 (by decide) false L mmEven mm_even_regular).2 hL
  have he : L ∩ mmEven = yrLangMismatch := by
    ext w
    change (w ∈ L ∧ (w.splitOn sep).length % 2 = 0) ↔ w ∈ yrLangMismatch
    constructor
    · rintro ⟨hm,hpar⟩
      have hf : 0 < (w.splitOn sep).length :=
        List.length_pos_iff.mpr (List.splitOn_ne_nil sep w)
      let b := (w.splitOn sep).length / 2
      have hn : (w.splitOn sep).length = 2*b := by
        change (w.splitOn sep).length = 2*((w.splitOn sep).length / 2)
        omega
      have hb : 1 ≤ b := by omega
      exact ⟨b,hb,hn,(mm_mirror_on_fields w b hb hn).mp ((mm_language_spec w).mp hm)⟩
    · rintro ⟨b,hb,hn,hp⟩
      change (w.splitOn sep).length = 2*b at hn
      exact ⟨(mm_language_spec w).mpr ((mm_mirror_on_fields w b hb hn).mpr hp),by omega⟩
  rw [he] at hmem
  exact hmem

end Agafonov.MultiheadLanguage
