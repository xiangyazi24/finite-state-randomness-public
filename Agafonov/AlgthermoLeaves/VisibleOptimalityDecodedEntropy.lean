module
public import Agafonov.AlgthermoLeaves.VisibleOptimalityTape
public import Agafonov.Algthermo.NormalMirror
public import Agafonov.Algthermo.AlignedEntropyDimension
public import Agafonov.FSD.BHVBlockEntropy
public import Agafonov.FSD.BHVEntropyDimension
public import Agafonov.FSD.BHVLogLossTransport
public import Agafonov.FSD.UniformGambler
@[expose] public section

/-!
# Entropy of decoded visible blocks

For Theorem 7.9 of *Pushdown dimension is at least half of finite-state dimension*,
the three-bit macro decoder recovers the source mirror tape cell by cell.
Its pushforward block law is precisely the empirical source block law,
and entropy cannot increase under the decoder.
-/

namespace Agafonov.Algthermo.Storage

open Filter Topology
open scoped BigOperators Topology

private def visibleSourceStage (j : ℕ) : Word :=
  mirror (lexStage j)

private theorem visibleSourceStage_pos (j : ℕ) :
    0 < (visibleSourceStage (j + 1)).length := by
  rw [visibleSourceStage, mirrorStage_length]
  positivity

private def visibleMacroDecode (a b : Bit) : Bit :=
  if a = 0 then
    if b = 1 then 0 else 1
  else
    if b = 0 then 0 else 1

private def visibleWordDecode : Word → Word
  | a :: b :: _ :: rest => visibleMacroDecode a b :: visibleWordDecode rest
  | _ => []

private theorem visibleWordDecode_append (u v : Word) (hu : 3 ∣ u.length) :
    visibleWordDecode (u ++ v) =
      visibleWordDecode u ++ visibleWordDecode v := by
  rcases hu with ⟨n, hn⟩
  induction n generalizing u with
  | zero =>
      have hu0 : u = [] := by
        simp only [Nat.mul_zero] at hn
        exact List.eq_nil_of_length_eq_zero hn
      subst u
      simp [visibleWordDecode]
  | succ n ih =>
      cases u with
      | nil =>
          simp at hn
      | cons a u =>
          cases u with
          | nil =>
              simp at hn; omega
          | cons b u =>
              cases u with
              | nil =>
                  simp at hn; omega
              | cons _ u =>
                  have htail : u.length = 3 * n := by
                    simp only [List.length_cons] at hn
                    omega
                  change visibleMacroDecode a b :: visibleWordDecode (u ++ v) =
                    visibleMacroDecode a b :: visibleWordDecode u ++ visibleWordDecode v
                  rw [ih u htail]
                  rfl

private theorem visibleWordDecode_getElem (w : Word) (m : ℕ)
    (hm : 3 * m + 2 < w.length) :
    (visibleWordDecode w)[m]? =
      some (visibleMacroDecode ((w[3 * m]?).getD 0)
        ((w[3 * m + 1]?).getD 0)) := by
  induction m generalizing w with
  | zero =>
      cases w with
      | nil =>
          simp at hm
      | cons a w =>
          cases w with
          | nil =>
              simp at hm
          | cons b w =>
              cases w with
              | nil =>
                  simp at hm
              | cons c w =>
                  simp [visibleWordDecode]
  | succ m ih =>
      cases w with
      | nil =>
          simp at hm
      | cons a w =>
          cases w with
          | nil =>
              simp at hm
          | cons b w =>
              cases w with
              | nil =>
                  simp at hm
              | cons _ w =>
                  have hm' : 3 * m + 2 < w.length := by
                    simp only [List.length_cons] at hm
                    omega
                  have h := ih w hm'
                  simpa [visibleWordDecode, Nat.mul_succ, Nat.add_assoc] using h

private theorem visibleWordDecode_phi (b : Bit) :
    visibleWordDecode (phiCode b) = [b] := by
  by_cases hb : b.val = 0
  · have hb' : b = 0 := Fin.ext hb
    subst b
    norm_num [visibleWordDecode, visibleMacroDecode, phiCode]
  · have hb1 : b.val = 1 := by
      have hlt := b.isLt
      omega
    have hb' : b = 1 := Fin.ext hb1
    subst b
    norm_num [visibleWordDecode, visibleMacroDecode, phiCode]

private theorem visibleWordDecode_psi (b : Bit) :
    visibleWordDecode (psiCode b) = [b] := by
  by_cases hb : b.val = 0
  · have hb' : b = 0 := Fin.ext hb
    subst b
    norm_num [visibleWordDecode, visibleMacroDecode, psiCode]
  · have hb1 : b.val = 1 := by
      have hlt := b.isLt
      omega
    have hb' : b = 1 := Fin.ext hb1
    subst b
    norm_num [visibleWordDecode, visibleMacroDecode, psiCode]

private theorem visibleMacroEncode_length (code : Bit → Word)
    (hcode : ∀ b, (code b).length = 3) (w : Word) :
    (macroEncode code w).length = w.length * 3 := by
  induction w with
  | nil =>
      simp [macroEncode]
  | cons b w ih =>
      change (code b ++ macroEncode code w).length = (w.length + 1) * 3
      rw [List.length_append, hcode b, ih]
      omega

private theorem visibleWordDecode_macroEncode (code : Bit → Word)
    (hcode : ∀ b, (code b).length = 3)
    (hdecode : ∀ b, visibleWordDecode (code b) = [b])
    (w : Word) :
    visibleWordDecode (macroEncode code w) = w := by
  induction w with
  | nil =>
      simp [macroEncode, visibleWordDecode]
  | cons b w ih =>
      change visibleWordDecode (code b ++ macroEncode code w) = b :: w
      have hdiv : 3 ∣ (code b).length := by
        refine ⟨1, ?_⟩
        simp [hcode b]
      rw [visibleWordDecode_append (code b) (macroEncode code w) hdiv]
      rw [hdecode b, ih]
      rfl

private theorem visibleWordDecode_stage (j : ℕ) :
    visibleWordDecode (visibleStage j) = visibleSourceStage j := by
  unfold visibleStage visibleSourceStage
  have hphi : ∀ b : Bit, (phiCode b).length = 3 := by
    intro b
    by_cases hb : b = 0 <;> simp [phiCode, hb]
  have hpsi : ∀ b : Bit, (psiCode b).length = 3 := by
    intro b
    by_cases hb : b = 0 <;> simp [psiCode, hb]
  have hdiv : 3 ∣ (macroEncode phiCode (lexStage j)).length := by
    rw [visibleMacroEncode_length phiCode hphi]
    exact ⟨(lexStage j).length, by ring⟩
  rw [visibleWordDecode_append _ _ hdiv]
  rw [visibleWordDecode_macroEncode phiCode hphi visibleWordDecode_phi]
  rw [visibleWordDecode_macroEncode psiCode hpsi visibleWordDecode_psi]
  rfl

private theorem visibleAssembly_length_eq (J : ℕ) :
    (stageAssembly visibleStage J).length =
      3 * (stageAssembly visibleSourceStage J).length := by
  induction J with
  | zero =>
      simp [stageAssembly]
  | succ J ih =>
      simp only [stageAssembly_succ, List.length_append, ih,
        visibleStage_length, visibleSourceStage, mirrorStage_length]
      ring

private theorem concatenate_prefix_assembly (stage : ℕ → Word)
    (hstage : ∀ j, 0 < (stage (j + 1)).length) (J : ℕ) :
    prefixList (concatenate stage) (stageAssembly stage J).length =
      stageAssembly stage J := by
  apply List.ext_getElem
  · simp [prefix_length]
  · intro i _hi hbound
    have h := concatenate_agrees_assembly stage hstage J i hbound
    simpa [prefixList, List.getElem?_eq_getElem hbound] using h

private theorem visibleAssembly_decode (J : ℕ) :
    visibleWordDecode (stageAssembly visibleStage J) =
      stageAssembly visibleSourceStage J := by
  induction J with
  | zero =>
      simp [stageAssembly, visibleWordDecode]
  | succ J ih =>
      have hdiv : 3 ∣ (stageAssembly visibleStage J).length := by
        refine ⟨(stageAssembly visibleSourceStage J).length, ?_⟩
        exact visibleAssembly_length_eq J
      calc
        visibleWordDecode (stageAssembly visibleStage (J + 1)) =
            visibleWordDecode (stageAssembly visibleStage J) ++
              visibleWordDecode (visibleStage (J + 1)) := by
                rw [stageAssembly_succ, visibleWordDecode_append _ _ hdiv]
        _ = stageAssembly visibleSourceStage J ++ visibleSourceStage (J + 1) := by
              rw [ih, visibleWordDecode_stage]
        _ = stageAssembly visibleSourceStage (J + 1) :=
              (stageAssembly_succ visibleSourceStage J).symm

private theorem prefixList_cell (x : Tape) (n i : ℕ) (hi : i < n) :
    (prefixList x n)[i]? = some (x i) := by
  have hi' : i < (prefixList x n).length := by
    simpa [prefix_length] using hi
  rw [List.getElem?_eq_getElem hi']
  simp [prefixList]

private theorem visibleDecodeCell (m : ℕ) :
    visibleMacroDecode (visibleWitnessTape (3 * m))
        (visibleWitnessTape (3 * m + 1)) = mirrorTape m := by
  let J := m + 1
  let sourceLen := (stageAssembly visibleSourceStage J).length
  have hbound : m < sourceLen := by
    have h := stageAssembly_length_ge visibleSourceStage visibleSourceStage_pos J
    dsimp [sourceLen, J] at h ⊢
    omega
  have hlen : (stageAssembly visibleStage J).length = 3 * sourceLen := by
    simpa [sourceLen] using visibleAssembly_length_eq J
  have hvisPrefix0 :=
    concatenate_prefix_assembly visibleStage visibleStage_pos J
  have hsrcPrefix0 :=
    concatenate_prefix_assembly visibleSourceStage visibleSourceStage_pos J
  have hvisPrefix :
      prefixList visibleWitnessTape (3 * sourceLen) =
        stageAssembly visibleStage J := by
    simpa [visibleWitnessTape, hlen] using hvisPrefix0
  have hsrcPrefix :
      prefixList mirrorTape sourceLen =
        stageAssembly visibleSourceStage J := by
    change prefixList (concatenate visibleSourceStage) sourceLen =
      stageAssembly visibleSourceStage J
    exact hsrcPrefix0
  have hdecodePrefix :
      visibleWordDecode (prefixList visibleWitnessTape (3 * sourceLen)) =
        prefixList mirrorTape sourceLen := by
    calc
      _ = visibleWordDecode (stageAssembly visibleStage J) := by
        rw [hvisPrefix]
      _ = stageAssembly visibleSourceStage J := visibleAssembly_decode J
      _ = _ := hsrcPrefix.symm
  have hidx : 3 * m + 2 <
      (prefixList visibleWitnessTape (3 * sourceLen)).length := by
    rw [prefix_length]
    omega
  have hget := visibleWordDecode_getElem
    (prefixList visibleWitnessTape (3 * sourceLen)) m hidx
  rw [hdecodePrefix] at hget
  have hsource := prefixList_cell mirrorTape sourceLen m hbound
  have h0 := prefixList_cell visibleWitnessTape (3 * sourceLen)
    (3 * m) (by omega)
  have h1 := prefixList_cell visibleWitnessTape (3 * sourceLen)
    (3 * m + 1) (by omega)
  rw [h0, h1] at hget
  have hpair :
      some (mirrorTape m) =
        some (visibleMacroDecode (visibleWitnessTape (3 * m))
          (visibleWitnessTape (3 * m + 1))) := by
    simpa using hsource.symm.trans hget
  exact (Option.some.inj hpair).symm

private def visibleBlockDecode (l : ℕ)
    (z : Fin (3 * l) → Bit) : Fin l → Bit :=
  fun i =>
    have hi : i.val < l := i.isLt
    have h0 : 3 * i.val < 3 * l := by omega
    have h1 : 3 * i.val + 1 < 3 * l := by omega
    visibleMacroDecode (z ⟨3 * i.val, h0⟩)
      (z ⟨3 * i.val + 1, h1⟩)

private theorem visibleBlockDecode_sample (l j : ℕ) :
    visibleBlockDecode l
      (fun i : Fin (3 * l) => visibleWitnessTape (j * (3 * l) + i.val)) =
    fun i : Fin l => mirrorTape (j * l + i.val) := by
  funext i
  dsimp [visibleBlockDecode]
  have h := visibleDecodeCell (j * l + i.val)
  have h0 : 3 * (j * l + i.val) = j * (3 * l) + 3 * i.val := by ring
  have h1 : 3 * (j * l + i.val) + 1 =
      j * (3 * l) + (3 * i.val + 1) := by ring
  rw [← h0, ← h1]
  exact h

private theorem visible_decode_stepBlockCount (l n : ℕ)
    (b : Fin l → Bit) :
    (∑ z : Fin (3 * l) → Bit,
      if visibleBlockDecode l z = b then
        stepBlockCount visibleWitnessTape (List.ofFn z) (3 * l) 0 (n + 1)
      else 0) =
    stepBlockCount mirrorTape (List.ofFn b) l 0 (n + 1) := by
  classical
  simp only [stepBlockCount, Nat.zero_add]
  calc
    (∑ z : Fin (3 * l) → Bit,
      if visibleBlockDecode l z = b then
        ∑ j ∈ Finset.range (n + 1),
          blockIndicator visibleWitnessTape (List.ofFn z) (j * (3 * l))
      else 0)
      =
    ∑ z : Fin (3 * l) → Bit,
      ∑ j ∈ Finset.range (n + 1),
        if visibleBlockDecode l z = b then
          blockIndicator visibleWitnessTape (List.ofFn z) (j * (3 * l))
        else 0 := by
          apply Finset.sum_congr rfl
          intro z hz
          by_cases h : visibleBlockDecode l z = b <;> simp [h]
    _ =
    ∑ j ∈ Finset.range (n + 1),
      ∑ z : Fin (3 * l) → Bit,
        if visibleBlockDecode l z = b then
          blockIndicator visibleWitnessTape (List.ofFn z) (j * (3 * l))
        else 0 := by
          rw [Finset.sum_comm]
    _ =
    ∑ j ∈ Finset.range (n + 1),
      blockIndicator mirrorTape (List.ofFn b) (j * l) := by
          apply Finset.sum_congr rfl
          intro j hj
          let z₀ : Fin (3 * l) → Bit :=
            fun i => visibleWitnessTape (j * (3 * l) + i.val)
          have hdecode :
              visibleBlockDecode l z₀ =
                fun i : Fin l => mirrorTape (j * l + i.val) := by
            simpa [z₀] using visibleBlockDecode_sample l j
          have hword :
              prefixList (fun t => visibleWitnessTape (j * (3 * l) + t)) (3 * l) =
                List.ofFn z₀ := by
            apply List.ext_getElem
            · simp
            · intro i _hi hbound
              simp [prefixList, z₀]
          have hblock (z : Fin (3 * l) → Bit) :
              blockIndicator visibleWitnessTape (List.ofFn z) (j * (3 * l)) =
                if z = z₀ then 1 else 0 := by
            unfold blockIndicator
            have hlen : (List.ofFn z).length = 3 * l := by simp
            rw [hlen, hword]
            by_cases hz : z = z₀
            · subst z
              simp
            · have hne : ¬ (List.ofFn z₀ == List.ofFn z) := by
                intro he
                have heq : List.ofFn z₀ = List.ofFn z := beq_iff_eq.mp he
                apply hz
                funext i
                have hi₀ : i.val < (List.ofFn z₀).length := by simp
                have hi₁ : i.val < (List.ofFn z).length := by simp
                have hget := congrArg (fun v : Word => v[i.val]?) heq
                have hget' : some (z₀ i) = some (z i) := by
                  simpa [List.getElem?_eq_getElem hi₀,
                    List.getElem?_eq_getElem hi₁] using hget
                exact (Option.some.inj hget').symm
              simp [hne, hz]
          have hsource :
              blockIndicator mirrorTape (List.ofFn b) (j * l) =
                if visibleBlockDecode l z₀ = b then 1 else 0 := by
            unfold blockIndicator
            have hlen : (List.ofFn b).length = l := by simp
            have hsourceWord :
                prefixList (fun t => mirrorTape (j * l + t)) l =
                  List.ofFn (fun i : Fin l => mirrorTape (j * l + i.val)) := rfl
            rw [hlen, hsourceWord]
            have hiff :
                (List.ofFn (fun i : Fin l => mirrorTape (j * l + i.val)) ==
                    List.ofFn b) ↔ visibleBlockDecode l z₀ = b := by
              constructor
              · intro he
                have heq : List.ofFn (fun i : Fin l => mirrorTape (j * l + i.val)) =
                    List.ofFn b := beq_iff_eq.mp he
                have hfun : (fun i : Fin l => mirrorTape (j * l + i.val)) = b := by
                  funext i
                  have hi₀ :
                      i.val <
                        (List.ofFn (fun i : Fin l => mirrorTape (j * l + i.val))).length := by
                    simp
                  have hi₁ : i.val < (List.ofFn b).length := by simp
                  have hget := congrArg (fun v : Word => v[i.val]?) heq
                  have hget' :
                      some (mirrorTape (j * l + i.val)) = some (b i) := by
                    simpa [List.getElem?_eq_getElem hi₀,
                      List.getElem?_eq_getElem hi₁] using hget
                  exact Option.some.inj hget'
                exact hdecode.trans hfun
              · intro h
                have hfun :
                    (fun i : Fin l => mirrorTape (j * l + i.val)) = b := by
                  simpa [hdecode] using h
                exact beq_iff_eq.mpr (congrArg List.ofFn hfun)
            simp [hiff]
          have hinner :
              (∑ z : Fin (3 * l) → Bit,
                if visibleBlockDecode l z = b then
                  blockIndicator visibleWitnessTape (List.ofFn z) (j * (3 * l))
                else 0) =
                if visibleBlockDecode l z₀ = b then 1 else 0 := by
            by_cases hdec : visibleBlockDecode l z₀ = b
            · calc
                _ = ∑ z : Fin (3 * l) → Bit, if z = z₀ then 1 else 0 := by
                  apply Finset.sum_congr rfl
                  intro z hz
                  rw [hblock z]
                  by_cases hz0 : z = z₀ <;> simp [hz0, hdec]
                _ = 1 := by simp
                _ = if visibleBlockDecode l z₀ = b then 1 else 0 := by
                  simp [hdec]
            · calc
                _ = ∑ z : Fin (3 * l) → Bit, 0 := by
                  apply Finset.sum_congr rfl
                  intro z hz
                  rw [hblock z]
                  by_cases hz0 : z = z₀ <;> simp [hz0, hdec]
                _ = 0 := by simp
                _ = if visibleBlockDecode l z₀ = b then 1 else 0 := by
                  simp [hdec]
          exact hinner.trans hsource.symm
    _ = ∑ x ∈ Finset.range (n + 1),
          blockIndicator mirrorTape (List.ofFn b) (x * l) := by
          rfl

private noncomputable def visibleDecodeIndex (l : ℕ)
    (a : Fin (Fintype.card (Fin (3 * l) → Bit))) :
    Fin (Fintype.card (Fin l → Bit)) :=
  (blockWordEquiv 2 l).symm
    (visibleBlockDecode l (blockWordEquiv 2 (3 * l) a))

private noncomputable def visibleDecodedLaw (l n : ℕ) :
    LetterDistribution (Fintype.card (Fin l → Bit)) where
  prob i :=
    ∑ a : Fin (Fintype.card (Fin (3 * l) → Bit)),
      if visibleDecodeIndex l a = i then
        (empiricalBlockLaw visibleWitnessTape (3 * l) n).prob a
      else 0
  nonneg i := by
    apply Finset.sum_nonneg
    intro a ha
    by_cases h : visibleDecodeIndex l a = i
    · simpa [h] using
        (empiricalBlockLaw visibleWitnessTape (3 * l) n).nonneg a
    · simp [h]
  sum_eq_one := by
    classical
    rw [Finset.sum_comm]
    calc
      _ = ∑ a : Fin (Fintype.card (Fin (3 * l) → Bit)),
          (empiricalBlockLaw visibleWitnessTape (3 * l) n).prob a := by
            apply Finset.sum_congr rfl
            intro a ha
            simp
      _ = 1 := (empiricalBlockLaw visibleWitnessTape (3 * l) n).sum_eq_one

private theorem visibleDecodedLaw_prob_eq_mirrorEmpirical (l n : ℕ)
    (i : Fin (Fintype.card (Fin l → Bit))) :
    (visibleDecodedLaw l n).prob i =
      (empiricalBlockLaw mirrorTape l n).prob i := by
  classical
  let b := blockWordEquiv 2 l i
  change
    (∑ a : Fin (Fintype.card (Fin (3 * l) → Bit)),
      if (blockWordEquiv 2 l).symm
          (visibleBlockDecode l (blockWordEquiv 2 (3 * l) a)) = i then
        (stepBlockCount visibleWitnessTape
          (List.ofFn (blockWordEquiv 2 (3 * l) a)) (3 * l) 0 (n + 1) : ℝ) / (n + 1)
      else 0) =
    (stepBlockCount mirrorTape (List.ofFn b) l 0 (n + 1) : ℝ) / (n + 1)
  have hcond (a : Fin (Fintype.card (Fin (3 * l) → Bit))) :
      ((blockWordEquiv 2 l).symm
        (visibleBlockDecode l (blockWordEquiv 2 (3 * l) a)) = i) ↔
      visibleBlockDecode l (blockWordEquiv 2 (3 * l) a) = b := by
    constructor
    · intro h
      have hh := congrArg (blockWordEquiv 2 l) h
      simpa [b] using hh
    · intro h
      simp [b, h]
  simp_rw [hcond]
  rw [(blockWordEquiv 2 (3 * l)).sum_comp
    (fun z : Fin (3 * l) → Bit =>
      if visibleBlockDecode l z = b then
        (stepBlockCount visibleWitnessTape (List.ofFn z) (3 * l) 0 (n + 1) : ℝ) / (n + 1)
      else 0)]
  calc
    _ =
      (∑ z : Fin (3 * l) → Bit,
        if visibleBlockDecode l z = b then
          (stepBlockCount visibleWitnessTape (List.ofFn z) (3 * l) 0 (n + 1) : ℝ)
        else 0) / (n + 1) := by
          change
            (∑ z ∈ Finset.univ,
              if visibleBlockDecode l z = b then
                (stepBlockCount visibleWitnessTape (List.ofFn z)
                  (3 * l) 0 (n + 1) : ℝ) / (n + 1)
              else 0) =
            (∑ z ∈ Finset.univ,
              if visibleBlockDecode l z = b then
                (stepBlockCount visibleWitnessTape (List.ofFn z)
                  (3 * l) 0 (n + 1) : ℝ)
              else 0) / (n + 1)
          calc
            _ = ∑ z ∈ Finset.univ,
                (if visibleBlockDecode l z = b then
                  (stepBlockCount visibleWitnessTape (List.ofFn z)
                    (3 * l) 0 (n + 1) : ℝ)
                 else 0) / (n + 1) := by
              apply Finset.sum_congr rfl
              intro z hz
              by_cases h : visibleBlockDecode l z = b <;> simp [h]
            _ = _ := by
              rw [← Finset.sum_div]
    _ = _ := by
          congr 1
          exact_mod_cast visible_decode_stepBlockCount l n b

private theorem visibleDecodedLaw_eq_mirrorEmpirical (l n : ℕ) :
    visibleDecodedLaw l n = empiricalBlockLaw mirrorTape l n := by
  classical
  cases hP : visibleDecodedLaw l n with
  | mk p hp hs =>
    cases hQ : empiricalBlockLaw mirrorTape l n with
    | mk q hq hsum =>
      have hpq : p = q := by
        funext i
        simpa [hP, hQ] using
          visibleDecodedLaw_prob_eq_mirrorEmpirical l n i
      subst q
      rfl
private theorem finite_entropy_map_le
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (p : A → ℝ) (q : B → ℝ) (f : A → B)
    (hp : ∀ a, 0 ≤ p a)
    (hq : ∀ b, q b = ∑ a, if f a = b then p a else 0) :
    (-(∑ b, q b * Real.log (q b)) / Real.log 2) ≤
      (-(∑ a, p a * Real.log (p a)) / Real.log 2) := by
  classical
  have hle (a : A) : p a ≤ q (f a) := by
    rw [hq]
    simpa using Finset.single_le_sum
      (f := fun a' => if f a' = f a then p a' else 0)
      (fun a' ha' => by
        by_cases h : f a' = f a <;> simp [h, hp])
      (Finset.mem_univ a)
  have hterm (a : A) :
      0 ≤ p a * Real.log (q (f a) / p a) := by
    by_cases hz : p a = 0
    · simp [hz]
    · have hp' : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hz)
      have hq' : 0 < q (f a) := lt_of_lt_of_le hp' (hle a)
      have hratio : 1 ≤ q (f a) / p a :=
        (le_div_iff₀ hp').2 (by simpa using hle a)
      exact mul_nonneg (hp a) (Real.log_nonneg hratio)
  have hlog (a : A) :
      p a * Real.log (q (f a) / p a) =
        p a * Real.log (q (f a)) - p a * Real.log (p a) := by
    by_cases hz : p a = 0
    · simp [hz]
    · have hp' : 0 < p a := lt_of_le_of_ne (hp a) (Ne.symm hz)
      have hq' : 0 < q (f a) := lt_of_lt_of_le hp' (hle a)
      rw [Real.log_div (ne_of_gt hq') hz]
      ring
  have hsum : 0 ≤ ∑ a, p a * Real.log (q (f a) / p a) :=
    Finset.sum_nonneg fun a ha => hterm a
  have hsumEq :
      (∑ a, p a * Real.log (q (f a))) -
        (∑ a, p a * Real.log (p a)) =
      ∑ a, p a * Real.log (q (f a) / p a) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    exact (hlog a).symm
  have hcross :
      (∑ a, p a * Real.log (q (f a))) =
        ∑ b, q b * Real.log (q b) := by
    calc
      _ = ∑ a, ∑ b, if f a = b then p a * Real.log (q b) else 0 := by
        apply Finset.sum_congr rfl
        intro a ha
        simp
      _ = ∑ b, ∑ a, if f a = b then p a * Real.log (q b) else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ b, (∑ a, if f a = b then p a else 0) * Real.log (q b) := by
        apply Finset.sum_congr rfl
        intro b hb
        calc
          (∑ a, if f a = b then p a * Real.log (q b) else 0) =
              ∑ a, (if f a = b then p a else 0) * Real.log (q b) := by
                apply Finset.sum_congr rfl
                intro a ha
                by_cases h : f a = b <;> simp [h]
          _ = (∑ a, if f a = b then p a else 0) * Real.log (q b) := by
                rw [← Finset.sum_mul]
      _ = ∑ b, q b * Real.log (q b) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [hq b]
  have hsumPos :
      0 ≤ (∑ b, q b * Real.log (q b)) -
        (∑ a, p a * Real.log (p a)) := by
    rw [← hcross, hsumEq]
    exact hsum
  have hnum :
      -(∑ b, q b * Real.log (q b)) ≤
        -(∑ a, p a * Real.log (p a)) := by
    linarith
  exact div_le_div_of_nonneg_right hnum
    (Real.log_pos (by norm_num)).le

private theorem visible_entropy_map_le
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (P : LetterDistribution (Fintype.card A))
    (Q : LetterDistribution (Fintype.card B))
    (eA : Fin (Fintype.card A) ≃ A)
    (eB : Fin (Fintype.card B) ≃ B)
    (f : A → B)
    (hQ : ∀ b, Q.prob (eB.symm b) =
      ∑ a, if f a = b then P.prob (eA.symm a) else 0) :
    Q.entropyBits ≤ P.entropyBits := by
  classical
  let p : A → ℝ := fun a => P.prob (eA.symm a)
  let q : B → ℝ := fun b => Q.prob (eB.symm b)
  have hp : ∀ a, 0 ≤ p a := fun a => P.nonneg (eA.symm a)
  have hq : ∀ b, q b = ∑ a, if f a = b then p a else 0 := by
    intro b
    simpa [p, q] using hQ b
  have hPsum :
      (∑ a : A, p a * Real.log (p a)) =
        ∑ i : Fin (Fintype.card A), P.prob i * Real.log (P.prob i) := by
    simpa [p] using eA.symm.sum_comp
      (fun i => P.prob i * Real.log (P.prob i))
  have hQsum :
      (∑ b : B, q b * Real.log (q b)) =
        ∑ i : Fin (Fintype.card B), Q.prob i * Real.log (Q.prob i) := by
    simpa [q] using eB.symm.sum_comp
      (fun i => Q.prob i * Real.log (Q.prob i))
  change
    (-(∑ i : Fin (Fintype.card B), Q.prob i * Real.log (Q.prob i)) /
      Real.log 2) ≤
    (-(∑ i : Fin (Fintype.card A), P.prob i * Real.log (P.prob i)) /
      Real.log 2)
  rw [← hQsum, ← hPsum]
  exact finite_entropy_map_le p q f hp hq

/-- Decoding a visible block recovers its source block, so its entropy is at least the source entropy. -/
theorem visibleEmpirical_entropy_ge_mirror (l n : ℕ) :
    (empiricalBlockLaw mirrorTape l n).entropyBits ≤
      (empiricalBlockLaw visibleWitnessTape (3 * l) n).entropyBits := by
  classical
  rw [← visibleDecodedLaw_eq_mirrorEmpirical l n]
  exact visible_entropy_map_le
    (empiricalBlockLaw visibleWitnessTape (3 * l) n)
    (visibleDecodedLaw l n)
    (blockWordEquiv 2 (3 * l))
    (blockWordEquiv 2 l)
    (visibleBlockDecode l)
    (by
      intro b
      let P := empiricalBlockLaw visibleWitnessTape (3 * l) n
      let eA := blockWordEquiv 2 (3 * l)
      let eB := blockWordEquiv 2 l
      change
        (∑ a : Fin (Fintype.card (Fin (3 * l) → Bit)),
          if eB.symm (visibleBlockDecode l (eA a)) = eB.symm b then
            P.prob a else 0) =
        ∑ z : Fin (3 * l) → Bit,
          if visibleBlockDecode l z = b then
            P.prob (eA.symm z) else 0
      have hreindex :
          (∑ a : Fin (Fintype.card (Fin (3 * l) → Bit)),
            if eB.symm (visibleBlockDecode l (eA a)) = eB.symm b then
              P.prob a else 0) =
          ∑ z : Fin (3 * l) → Bit,
            if eB.symm (visibleBlockDecode l z) = eB.symm b then
              P.prob (eA.symm z) else 0 := by
        simpa only [Equiv.symm_apply_apply] using
          (eA.sum_comp (fun z : Fin (3 * l) → Bit =>
            if eB.symm (visibleBlockDecode l z) = eB.symm b then
              P.prob (eA.symm z) else 0))
      rw [hreindex]
      apply Finset.sum_congr rfl
      intro z hz
      have hiff :
          eB.symm (visibleBlockDecode l z) = eB.symm b ↔
            visibleBlockDecode l z = b := by
        constructor
        · intro hh
          have hh' := congrArg eB hh
          simpa using hh'
        · intro hh
          simp [hh]
      simp only [hiff])

end Agafonov.Algthermo.Storage
