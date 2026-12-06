module
public import Agafonov.Algthermo.Heads.BackwardFlagLag
public import Agafonov.Algthermo.Heads.FlaggedNoncontact
@[expose] public section

/-!
# Physical delay of the copied source ranks

The flag-and-copy argument of *Selection-based multi-head
Kamae–Weiss* (§3.7.2) uses a single backwards flag delay at each
block entrance. A uniform density bound on short flag intervals
converts nearby source ranks to a short physical band.
-/

namespace Agafonov.Algthermo.Heads

open Algthermo Multihead
open scoped Classical

private theorem flag_rank_mono (f : ℕ → Fin 2) :
    Monotone (retained (fun i => f i = 1)) := by
  intro a b hab
  simpa only [Nat.add_sub_of_le hab] using (retainedIntervalBound (fun i => f i = 1) a (b-a)).1

private theorem flag_rank_attained (f : ℕ → Fin 2) (N rank : ℕ)
    (hr : rank < retained (fun i => f i = 1) N) :
    ∃ i < N, f i = 1 ∧ retained (fun j => f j = 1) i = rank := by
  induction N with
  | zero => simp [retained] at hr
  | succ N ih =>
    by_cases h : rank < retained (fun i => f i = 1) N
    · obtain ⟨i,hi,hf,he⟩ := ih h
      exact ⟨i,hi.trans (Nat.lt_succ_self N),hf,he⟩
    · rw [retained_succ] at hr
      by_cases hf : f N = 1
      · rw [ite_eq_left hf] at hr
        exact ⟨N,Nat.lt_succ_self _,hf,by omega⟩
      · rw [ite_eq_right hf,Nat.add_zero] at hr
        exact (h hr).elim

private theorem flag_reverse_count (f : ℕ → Fin 2) (N n : ℕ) (hn : n ≤ N) :
    retained (fun i => f i = 1) (N-n) + retained (fun i => reversedFlags f N i = 1) n =
      retained (fun i => f i = 1) N := by
  induction n with
  | zero => simp [retained]
  | succ n ih =>
    let R := retained (fun i => f i = 1)
    let V := retained (fun i => reversedFlags f N i = 1)
    let b := if f (N-(n+1)) = 1 then 1 else 0
    have hindex : N-n = (N-(n+1))+1 := by omega
    have haddress : N-1-n = N-(n+1) := by omega
    have hR : R (N-n) = R (N-(n+1))+b := by
      change retained (fun i => f i = 1) (N-n) = _
      rw [hindex,retained_succ]
      unfold b R
      by_cases hf : f (N-(n+1)) = 1
      · rw [ite_eq_left hf,ite_eq_left hf]
      · rw [ite_eq_right hf,ite_eq_right hf]
    have hV : V (n+1) = V n+b := by
      change retained (fun i => reversedFlags f N i = 1) (n+1) = _
      rw [retained_succ]
      have he : reversedFlags f N n = f (N-(n+1)) := by rw [reversedFlags,haddress]
      unfold b
      by_cases hf : f (N-(n+1)) = 1
      · rw [ite_eq_left (he.trans hf),ite_eq_left hf]
      · rw [ite_eq_right (fun h => hf (he.symm.trans h)),ite_eq_right hf]
    change R (N-(n+1))+V (n+1) = R N
    calc
      _ = R (N-(n+1))+(V n+b) := by rw [hV]
      _ = (R (N-(n+1))+b)+V n := by ac_rfl
      _ = R N := by rw [← hR]; exact ih (by omega)

/-- If every short flag window has at least one quarter set flags,
an interval of length `d` lies within four times its rank length
plus one short window. -/
theorem flagRank_span (f : ℕ → Fin 2) (W N : ℕ) (hW : 0 < W)
    (hden : ∀ i, i+W ≤ N → W ≤
      4*(retained (fun j => f j = 1) (i+W)-retained (fun j => f j = 1) i))
    (a d : ℕ) (horizon : a+d ≤ N) :
    d ≤ 4*(retained (fun j => f j = 1) (a+d)-retained (fun j => f j = 1) a)+W := by
  let R := retained (fun j => f j = 1)
  have hblock (k : ℕ) (hk : a+k*W ≤ N) : k*W ≤ 4*(R (a+k*W)-R a) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc] at hk ⊢
      have h₁ := ih (by omega)
      have h₂ := hden (a+k*W) hk
      change W ≤ 4*(R (a+k*W+W)-R (a+k*W)) at h₂
      have h₃ := flag_rank_mono f (Nat.le_add_right a (k*W))
      have h₄ := flag_rank_mono f (Nat.le_add_right (a+k*W) W)
      change R a ≤ R (a+k*W) at h₃
      change R (a+k*W) ≤ R (a+k*W+W) at h₄
      omega
  have hmod := Nat.mod_lt d hW
  have hdec := Nat.mod_add_div d W
  rw [Nat.mul_comm W] at hdec
  have hk := hblock (d/W) (by omega)
  have hm := flag_rank_mono f (show a+(d/W)*W ≤ a+d by omega)
  change R (a+(d/W)*W) ≤ R (a+d) at hm
  change d ≤ 4*(R (a+d)-R a)+W
  omega

/-- The earliest candidate source rank determines a backward flag delay,
and any contact with the old data windows brings a trailer within a
short band of that delay. -/
theorem flagged_lag_of_trailing_contact {k : ℕ} (g : ℕ → ℕ) (f : ℕ → Fin 2)
    (N L a H W : ℕ) (p : Fin k → ℕ) (hW : 0 < W) (hH : H ≤ N)
    (hden : ∀ i, i+W ≤ N → W ≤
      4*(retained (fun j => f j = 1) (i+W)-retained (fun j => f j = 1) i))
    (hwin : 4*(2*g a+2)+W ≤ H) (hL : L < g a) (hLmin : 4 ≤ L)
    (hstart : a+g a < retained (fun j => f j = 1) N/2)
    (hflat : ∀ i, a ≤ i → i ≤ retained (fun j => f j = 1) N/2+L → g i = g a) :
    ∃ d ≤ 2*H, (∀ z w, z ≤ d → d < z+w → backwardFlagBand f N (2*g a+2) H z w) ∧
      (¬ flaggedNoncontact g f N L (flaggedPastData N L p) →
        ∃ i : Fin k, d ≤ (2*N-p i)+(10*L+2*W+10) ∧
          2*N-p i ≤ d+(10*L+2*W+10)) := by
  let R := retained (fun j => f j = 1)
  let κ := 2*g a+2
  have hdens := flagRank_span f W N hW hden (N-H) H (by omega)
  rw [Nat.sub_add_cancel hH] at hdens
  change H ≤ 4*(R N-R (N-H))+W at hdens
  change 4*κ+W ≤ H at hwin
  have hR : κ ≤ R N-R (N-H) := by omega
  have hpos : 0 < κ := by dsimp [κ]; omega
  have hlt : R N-κ < R N := by omega
  obtain ⟨u,hu,hfu,hru⟩ := flag_rank_attained f N (R N-κ) hlt
  change R u = R N-κ at hru
  have huH : N-H ≤ u := by
    by_contra! hsmall
    have hmono := flag_rank_mono f (show u+1 ≤ N-H by omega)
    have hu' := retained_succ (fun j => f j = 1) u
    rw [ite_eq_left hfu] at hu'
    change R (u+1) = R u+1 at hu'
    change R (u+1) ≤ R (N-H) at hmono
    omega
  let t := N-1-u
  let d := 2*(t+1)
  have ht : t < H := by dsimp [t]; omega
  have haddr : N-1-t = u := by dsimp [t]; omega
  have hnext : N-t = u+1 := by dsimp [t]; omega
  have hrev := flag_reverse_count f N t (by omega)
  rw [hnext,retained_succ,ite_eq_left hfu] at hrev
  change R u+1 + retained (fun i => reversedFlags f N i = 1) t = R N at hrev
  refine ⟨d,by dsimp [d]; omega,fun z w hz hw => ⟨t,ht,hz,hw,?_ ,?_⟩,?_⟩
  · simpa only [reversedFlags,haddr] using hfu
  · omega
  · intro hbad
    have hex : ∃ v ∈ flaggedPastData N L p, f v = 1 ∧
        R N-κ ≤ R v ∧ R v ≤ R N-κ+L+2 := by
      by_contra! h
      apply hbad
      exact ⟨a,hL,hstart,hflat,fun v hv hf hv' => (h v hv hf hv'.1).not_ge hv'.2⟩
    obtain ⟨v,hv,hfv,hmin,hmax⟩ := hex
    have huv : u ≤ v := by
      by_contra! hlt
      have hm := flag_rank_mono f (show v+1 ≤ u by omega)
      have hv' := retained_succ (fun j => f j = 1) v
      rw [ite_eq_left hfv] at hv'
      change R (v+1) = R v+1 at hv'
      change R (v+1) ≤ R u at hm
      omega
    obtain ⟨hvN,hvView⟩ := Finset.mem_filter.mp hv
    have hvlt : v < N := Finset.mem_range.mp hvN
    obtain ⟨i,hi,hupper⟩ := (Finset.mem_filter.mp hvView).2
    have hspan := flagRank_span f W N hW hden u (v-u) (by omega)
    rw [Nat.add_sub_of_le huv] at hspan
    change v-u ≤ 4*(R v-R u)+W at hspan
    have hd : d = 2*N-2*u := by dsimp [d,t]; omega
    refine ⟨i, ?_, ?_⟩ <;> omega

end Agafonov.Algthermo.Heads
