module
public import Agafonov.Closing.Holzer2.PackedSimulation
public import Agafonov.Closing.Holzer2.PaddingStart
@[expose] public section

/-!
# Exact-head compression for unary padding

Monien, *Two-way multihead automata over a one-letter alphabet*, Lemma 4.
After validating the word length, initialize the packed high coordinates
and run the original automaton on the longer virtual unary word.
-/

namespace Agafonov.Closing.Holzer2

open Agafonov.Holzer

noncomputable section

private def installPackedSeed {j b : ℕ} (hj : 0 < j) (hb : j < b) : HeadProg (j + 1) Unit :=
  headSeq (appendGroup (2 ^ b) (Fin.last j) (Fin.castSucc ⟨0, hj⟩)
    (packedSeed (packedMarker hb)).val)
    (headTupleSeq (fun i : Fin j => fun _ : Unit => mvH i.castSucc .right) ())

private theorem ct_installPackedSeed {j b r : ℕ} {w : List Bool}
    (hj : 0 < j) (hb : j < b) (hN : w.length = (2 ^ b) ^ (r + 1)) :
    CTr w (installPackedSeed hj hb) (fun _ => 0)
      (fun _ z => PackedCoordinates hb (r + 1) w.length (fun _ => 1) (fun _ => (true, false)) z) := by
  let s : Fin (j + 1) := Fin.castSucc ⟨0, hj⟩
  let ds := seedGroups (packedMarker hb) r
  have hdiv : w.length = (2 ^ b) * (2 ^ b) ^ r := by rw [hN, pow_succ']
  have hval : packedGroups ds = (packedSeed (packedMarker hb)).val * (2 ^ b) ^ r :=
    seedGroups_value _ _
  have hlen : ds.length = r + 1 := seedGroups_length _ _
  have hcap := packedGroups_lt ds
  rw [hlen, ← hN] at hcap
  have hus : Fin.last j ≠ s := (low_ne_packed ⟨0, hj⟩).symm
  unfold installPackedSeed
  refine ct_seq (ct_appendGroup (by positivity) hdiv (Fin.last j) s hus
    (packedSeed (packedMarker hb)).val (fun _ => 0) (by rw [← hval]; omega)) ?_
  intro v _ ⟨hvp, hvs, hvf⟩
  let I (m : ℕ) (_ : Unit) (c : Fin (j + 1) → ℕ) :=
    c (Fin.last j) = packedGroups ds ∧
      ∀ i : Fin j, c i.castSucc = if i.val < m then 1 else 0
  have hinit : I 0 () v := by
    refine ⟨by simpa [hval] using hvp, fun i => ?_⟩
    simp only [Nat.not_lt_zero, ite_false]
    by_cases hi : i.castSucc = s
    · rw [hi, hvs]
    · exact hvf _ (low_ne_packed i) hi
  have hiSeq : CTr w (headTupleSeq (fun i : Fin j => fun _ : Unit => mvH i.castSucc .right) ())
      v (I j) := by
    refine ct_headTupleSeq _ I ?_ _ _ hinit
    intro i u c _ ⟨hc, ht⟩
    have hz : c i.castSucc = 0 := by simpa using ht i
    refine ct_weaken (ct_inc' i.castSucc c (by omega)) ?_
    intro _ z ⟨he, hf⟩
    refine ⟨(hf _ (low_ne_packed i).symm).trans hc, fun a => ?_⟩
    by_cases hai : a = i
    · subst a
      simp [he, hz]
    · have hne : a.castSucc ≠ i.castSucc := by
        intro h
        have he : a.val = i.val := congrArg (fun v : Fin (j + 1) => v.val) h
        exact hai (Fin.ext he)
      have hv : a.val ≠ i.val := fun h => hai (Fin.ext h)
      have ht' : a.val < i.val + 1 ↔ a.val < i.val := by omega
      simp only [hf _ hne, ht a, ht']
  refine ct_weaken hiSeq ?_
  intro _ z ⟨hpack, hlows⟩
  refine ⟨ds, hlen, seedGroups_terminated _ _, hpack, fun i => ?_⟩
  have hz : groupTrack (packedTrack hb i) ds = 0 :=
    seedGroups_track (packedMarker hb) (packedTrack hb i) (packedMarker_ne hb i).symm r
  have hp := hlows i
  have htwo : 1 < 2 ^ (r + 1) :=
    (Nat.succ_le_succ (Nat.zero_le r)).trans_lt Nat.lt_two_pow_self
  simp [hz, hp, i.isLt, htwo.ne]

private def compressionMain {j q b : ℕ} (hj : 0 < j) (hb : j < b)
    (M : HolzerMachine (Fin 1) j q) : HeadProg (j + 1) Bool :=
  headSeq (installPackedSeed hj hb)
    (.loop inferInstance (unarySimulationBody M Prod.fst packedObserve (packedAction hb))
      (M.start, fun _ => (true, false)))

private def compressionProgram {j q b : ℕ} (hj : 0 < j) (hb : j < b)
    (M : HolzerMachine (Fin 1) j q) : HeadProg (j + 1) Bool := by
  classical
  exact paddingDispatch b (by omega) (Fin.castSucc ⟨0, hj⟩) (Fin.last j)
    (decide (HolzerUniformAccepts M [0])) (compressionMain hj hb M)

private theorem compression_accepts {j q b : ℕ} {w : List Bool}
    (hj : 0 < j) (hb : j < b) (M : HolzerMachine (Fin 1) j q) :
    (∃ z, HeadExec w (compressionProgram hj hb M) (headOrigin (j + 1) w.length) true z) ↔
      ∃ r, w.length = 2 ^ (b * r) ∧
        HolzerUniformAccepts M (List.replicate (2 ^ ((b + 1) * r)) 0) := by
  classical
  unfold compressionProgram
  refine paddingDispatch_accepts b (by omega) _ _ (low_ne_packed ⟨0, hj⟩) _ _
    (fun r => HolzerUniformAccepts M (List.replicate (2 ^ ((b + 1) * r)) 0)) ?_ ?_ _
  · exact decide_eq_true_iff
  · intro r hr u hu
    let x := List.replicate (2 ^ ((b + 1) * (r + 1))) (0 : Fin 1)
    have hN : w.length = (2 ^ b) ^ (r + 1) := by rwa [← pow_mul]
    have hx : x.length = 2 ^ (r + 1) * w.length := by
      simp only [x, List.length_replicate, hr, Nat.add_mul, Nat.one_mul, pow_add]
      exact Nat.mul_comm _ _
    have hround := unarySimulationBody_round (packedSimulationMacros hb M x w hN hx)
    unfold compressionMain headSeq
    refine exec_accept_bind (ct_installPackedSeed hj hb hN u hu) ?_
    intro _ v hv
    exact unarySimulation_loop_accepts hround ⟨rfl, hv⟩

/-- A recognizer on padding exponent `b+1` compresses to exponent `b`
with one more head (Monien, Lemma 4). -/
theorem monien_compress {L : Set (List (Fin 1))} {b j : ℕ} (hj : 0 < j) (hb : j < b)
    (h : holzerUnaryPad (b + 1) L ∈ HolzerUniformClass (Fin 1) j false false) :
    holzerUnaryPad b L ∈ HolzerUniformClass (Fin 1) (j + 1) false false := by
  obtain ⟨_, _, _, q, M, _, _, hM⟩ := h
  let P := compressionProgram hj hb M
  have hc := unary_nfa_class_of_headProg (Nat.succ_pos j) P
  have he :
      {w : List (Fin 1) | ∃ v, HeadExec (unaryToBool w) P
        (headOrigin (j + 1) (unaryToBool w).length) true v} = holzerUnaryPad b L := by
    ext w
    change (∃ v, HeadExec (unaryToBool w) P
      (headOrigin (j + 1) (unaryToBool w).length) true v) ↔ w ∈ holzerUnaryPad b L
    change (∃ v, HeadExec (unaryToBool w) (compressionProgram hj hb M)
      (headOrigin (j + 1) (unaryToBool w).length) true v) ↔ w ∈ holzerUnaryPad b L
    rw [compression_accepts hj hb M]
    simp only [unaryToBool_length]
    constructor
    · rintro ⟨r, hw, hacc⟩
      have hx : (List.replicate (2 ^ ((b + 1) * r)) (0 : Fin 1))
          ∈ holzerUnaryPad (b + 1) L := hM ▸ hacc
      have hr := (unaryPad_word_iff L (Nat.succ_pos b) r _ (List.length_replicate ..)).mp hx
      exact (unaryPad_word_iff L (by omega) r w hw).mpr hr
    · rintro ⟨r, hr, rfl⟩
      refine ⟨r, List.length_replicate .., ?_⟩
      change List.replicate (2 ^ ((b + 1) * r)) 0 ∈ HolzerUniformLanguage M
      rw [hM]
      exact ⟨r, hr, rfl⟩
  rwa [he] at hc


end

end Agafonov.Closing.Holzer2
