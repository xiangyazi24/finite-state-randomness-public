module
public import Agafonov.Holzer.UnaryDiagTotal
public import Agafonov.Holzer.UnaryMachineRunEncoding
public import Agafonov.Holzer.UnaryDiagCodeEx
public import Agafonov.Holzer.Trajectory
@[expose] public section

/-!
# The diagonal language is not in `D2(k)` (Holzer 2002, Theorem 17, lower bound)

A deterministic `k`-head machine for the diagonal language `Dk` is turned into a table,
totalized, and coded by an odd number `e`; on the tape length `B ^ (e * 2 ^ j)` the code
`e` decides the opposite of what the machine does.
-/

namespace Agafonov.Holzer.Diag

open Agafonov.Holzer.Sim

/-- Two odd numbers with equal products by powers of two are equal. -/
theorem odd_mul_pow_inj {e e' j j' : ℕ} (he : Odd e) (he' : Odd e')
    (h : e * 2 ^ j = e' * 2 ^ j') : e = e' := by
  have key : ∀ {a b m n : ℕ}, Odd a → Odd b → m ≤ n → a * 2 ^ m = b * 2 ^ n → a = b := by
    intro a b m n ha hb hmn hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have h1 : a = b * 2 ^ d := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [hab, pow_add]
      ring
    cases d with
    | zero => simpa using h1
    | succ d =>
      exfalso
      have h2 : Even a := by
        rw [h1, pow_succ]
        exact ⟨b * 2 ^ d, by ring⟩
      exact (Nat.not_even_iff_odd.2 ha) h2
  rcases le_total j j' with hj | hj
  · exact key he he' hj h
  · exact (key he' he hj h.symm).symm

/-- The diagonal language is not accepted by a deterministic `k`-head machine. -/
theorem dk_not_in_class (k B : ℕ) (w0 : ℕ → ℕ) (hB : 2 ≤ B) :
    Dk k B w0 ∉ HolzerUniformClass (Fin 1) k true false := by
  rintro ⟨_, _, _, q, M, hdet, _, hL⟩
  have hd : HolzerDeterministic M.instruction := hdet rfl
  obtain ⟨hTok, hAcc, hDich⟩ := totalTab_spec (tabOf_ok M hd)
  obtain ⟨e, he, hq, hact, hfin⟩ := exists_code k (totalTab (tabOf M hd)) hTok
  set T' := totalTab (tabOf M hd) with hT'
  -- the diagonal length
  set j := w0 e with hj
  have hwj : w0 e ≤ e * 2 ^ j := by
    have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    have h2 : 2 ^ j ≤ e * 2 ^ j := Nat.le_mul_of_pos_left _ he.pos
    omega
  set N := B ^ (e * 2 ^ j) with hN
  have hNpos : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  set u : List (Fin 1) := List.replicate (N - 1) 0 with hu
  have hlen : u.length + 1 = N := by
    rw [hu, List.length_replicate]
    omega
  -- membership in the diagonal language
  have hmem : u ∈ Dk k B w0 ↔ BlocksNon N (codeTab k e) := by
    constructor
    · rintro ⟨e', j', he', hN', hw', hb⟩
      rw [hlen] at hN' hb
      have hinj : e * 2 ^ j = e' * 2 ^ j' :=
        Nat.pow_right_injective hB (show B ^ (e * 2 ^ j) = B ^ (e' * 2 ^ j') from
          hN.symm.trans hN')
      have hee : e = e' := odd_mul_pow_inj he he' hinj
      rw [hee]
      exact hb
    · intro hb
      exact ⟨e, j, he, by rw [hlen], hwj, by rw [hlen]; exact hb⟩
  have hcongr : BlocksNon N T' ↔ BlocksNon N (codeTab k e) :=
    blocksNon_congr N hTok hq.symm (fun s v => (hact s v).symm) hfin
  have hblk : BlocksNon N T' ↔ ¬ AccTab N T' := by
    constructor
    · intro hb ha
      exact accTab_not_blocks N T' ⟨ha, hb⟩
    · intro hna
      rcases hDich N hNpos with ha | hb
      · exact (hna ha).elim
      · exact hb
  have hM : u ∈ Dk k B w0 ↔ AccTab N T' := by
    rw [← hL, tabOf_accepts M hd u, hlen]
    exact (hAcc N hNpos).symm
  have : u ∈ Dk k B w0 ↔ ¬ u ∈ Dk k B w0 := by
    constructor
    · intro h hu'
      exact hblk.1 (hcongr.2 (hmem.1 h)) (hM.1 hu') |>.elim
    · intro h
      by_contra hn
      exact h (hM.2 (by_contra fun hna => hn (hmem.2 (hcongr.1 (hblk.2 hna)))))
  tauto

end Agafonov.Holzer.Diag
