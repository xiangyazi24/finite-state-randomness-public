module
public import Agafonov.Algthermo.MirrorLiteralProduct
public import Agafonov.Algthermo.CutMirrorSchedule
@[expose] public section

namespace Agafonov.Algthermo.Storage
open scoped Classical BigOperators
noncomputable section

/-- Read a finite half-word in disjoint width-`k` blocks. -/
def mirrorHalfMacros (u : Word) (k q : ℕ) : List (MirrorMacroBlock k) :=
  List.ofFn fun j : Fin q => fun i => (u[j.val*k+i.val]?).getD 0

private theorem macro_cell_lt {j i q k : ℕ} (hj : j<q) (hi : i<k) :
    j*k+i<q*k :=
  (Nat.add_lt_add_left hi _).trans_le (by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_iff.mpr hj))

private theorem macro_reverse_rank {j i q k : ℕ} (hj : j<q) (hi : i<k) :
    q*k-1-(j*k+i)=(q-1-j)*k+(k-1-i) := by
  have H := congrArg (fun n : ℕ => n*k) (show q-1-j+j+1=q by omega)
  simp only [Nat.add_mul,one_mul] at H
  omega

private theorem mirrorHalfMacros_cell_nat (u : Word) (k q : ℕ) (hu : u.length=q*k)
    (j : ℕ)
    (hj0 : j < (mirrorHalfMacros u k q ++
      reflectedMacros macroWordReverse (mirrorHalfMacros u k q)).length) (i : Fin k) :
    (mirror u)[j*k+i.val]? =
      some (((mirrorHalfMacros u k q ++
        reflectedMacros macroWordReverse (mirrorHalfMacros u k q))[j]'(hj0)) i) := by
  let l := mirrorHalfMacros u k q
  have hl : l.length=q := List.length_ofFn
  have hcell (b : ℕ) (hb : b < l.length) (ii : Fin k) :
      (l[b]'hb) ii = (u[b*k+ii.val]?).getD 0 :=
    congrFun (List.getElem_ofFn (f := fun a : Fin q => fun ii : Fin k =>
      (u[a.val*k+ii.val]?).getD 0) (i := b) hb) ii
  change (u++u.reverse)[j*k+i.val]? =
    some (((l++reflectedMacros macroWordReverse l)[j]'(hj0)) i)
  by_cases hj : j<q
  · have huj : j*k+i.val<u.length := hu ▸ macro_cell_lt hj i.isLt
    have hlj : j<l.length := by omega
    simp only [List.getElem?_append_left huj,List.getElem_append_left hlj]
    simp only [hcell j hlj i, List.getElem?_eq_getElem huj, Option.getD_some]
  · have hqj : q ≤ j := by omega
    let a := j-q
    have hj2 : j<q+q := by
      change j<(l++reflectedMacros macroWordReverse l).length at hj0
      simpa only [List.length_append,reflectedMacros,List.length_map,List.length_reverse,hl] using hj0
    have ha : a<q := by dsimp [a]; omega
    have heq : j*k=q*k+a*k := by
      rw [← Nat.add_mul]
      congr 1
      dsimp [a]
      omega
    have hindex : j*k+i.val-u.length = a*k+i.val := by omega
    have hcut : u.length≤j*k+i.val := by omega
    have har : a*k+i.val<u.length := hu ▸ macro_cell_lt ha i.isLt
    rw [List.getElem?_append_right hcut,hindex,List.getElem?_reverse har]
    have hlj : l.length≤j := by omega
    have hA : a < (reflectedMacros macroWordReverse l).length := by
      simpa only [reflectedMacros, List.length_map, List.length_reverse, hl] using ha
    have heA : j - l.length = a := by rw [hl]
    have happend : (l ++ reflectedMacros macroWordReverse l)[j]'hj0 =
        (reflectedMacros macroWordReverse l)[a]'hA :=
      (List.getElem_append_right (as := l) (bs := reflectedMacros macroWordReverse l)
        (i := j) hlj (h₂ := hj0)).trans (getElem_congr_idx heA)
    have haRev : a < l.reverse.length := by
      simpa only [List.length_reverse, hl] using ha
    have hmap : (reflectedMacros macroWordReverse l)[a]'hA =
        macroWordReverse (l.reverse[a]'haRev) := List.getElem_map macroWordReverse
    have hback : l.length-1-a < l.length := by omega
    have hreverse : l.reverse[a]'haRev = l[l.length-1-a]'hback :=
      List.getElem_reverse haRev
    rw [happend, hmap, hreverse]
    change u[u.length-1-(a*k+i.val)]? = some ((l[l.length-1-a]'hback) (Fin.rev i))
    have hrev : u.length-1-(a*k+i.val)=(q-1-a)*k+(k-1-i.val) := by
      rw [hu]
      exact macro_reverse_rank ha i.isLt
    rw [hrev]
    have hvalid : (q-1-a)*k+(k-1-i.val)<u.length :=
      hu ▸ macro_cell_lt (by omega) (by omega)
    rw [List.getElem?_eq_getElem hvalid]
    rw [hcell (l.length-1-a) hback (Fin.rev i), hl, Fin.val_rev]
    have hind : (q-1-a)*k+(k-(i.val+1))=(q-1-a)*k+(k-1-i.val) := by omega
    simp only [hind, List.getElem?_eq_getElem hvalid, Option.getD_some]

theorem mirrorHalfMacros_cell (u : Word) (k q : ℕ) (hu : u.length=q*k)
    (j : Fin ((mirrorHalfMacros u k q ++
      reflectedMacros macroWordReverse (mirrorHalfMacros u k q)).length)) (i : Fin k) :
    (mirror u)[j.val*k+i.val]? =
      some ((mirrorHalfMacros u k q ++
        reflectedMacros macroWordReverse (mirrorHalfMacros u k q)).get j i) :=
  mirrorHalfMacros_cell_nat u k q hu j.val j.isLt i

private theorem mirrorHalfMacros_length (u : Word) (k q : ℕ) :
    (mirrorHalfMacros u k q ++
      reflectedMacros macroWordReverse (mirrorHalfMacros u k q)).length=2*q := by
  simp [reflectedMacros,mirrorHalfMacros,two_mul]

/-- Transfer the cell equation to a stage in a fixed later finite word. -/
theorem mirrorHalfMacros_stage_cell (u W : Word) (pre tail : Word) (k q : ℕ)
    (hu : u.length=q*k) (hW : W=pre++mirror u++tail)
    (j : Fin ((mirrorHalfMacros u k q ++
      reflectedMacros macroWordReverse (mirrorHalfMacros u k q)).length)) (i : Fin k) :
    W[pre.length+j.val*k+i.val]? =
      some ((mirrorHalfMacros u k q ++
        reflectedMacros macroWordReverse (mirrorHalfMacros u k q)).get j i) := by
  have hi : j.val*k+i.val<(mirror u).length := by
    have hj : j.val<2*q := j.isLt.trans_eq (mirrorHalfMacros_length u k q)
    have H := macro_cell_lt hj i.isLt
    simpa [mirror,hu,two_mul,Nat.add_mul] using H
  rw [hW,List.append_assoc,List.getElem?_append_right (by omega)]
  rw [show pre.length+j.val*k+i.val-pre.length=j.val*k+i.val by omega,
    List.getElem?_append_left hi]
  exact mirrorHalfMacros_cell u k q hu j i

section
variable (t : ℕ) (hk : 0<(2^t:ℕ)) (phase : Fin (2^t))
  (he : (0:ℚ)<(1/2)^(t+1)) (hle : (1/2:ℚ)^(t+1)≤1/2) (τ : Timing)
local notation "k" => (2^t:ℕ)
local notation "ε" => ((1/2:ℚ)^(t+1))
local notation "G" => mirrorMacroGambler k hk phase ε he hle τ
local notation "ENC" => mirrorEncodedConfig k hk phase ε he hle τ

private theorem mirrorEndpoint_floor (w : Word) (n b : ℕ) (hb : n+b≤w.length) :
    (1/2:ℝ)^((t+1)*b) ≤ mirrorLiteralSlice G w n b := by
  unfold mirrorLiteralSlice
  rw [pow_mul]
  have hpow : (∏ _i : Fin b,(1/2:ℝ)^(t+1)) = ((1/2:ℝ)^(t+1))^b := by simp
  rw [← hpow]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  obtain ⟨c,hc⟩ := mirrorMacroGambler_snapshot k hk phase ε he hle τ w (n+i.val)
    (by have := i.isLt; omega)
  have htime : (G).timing = τ := rfl
  rw [htime,hc]
  have h (a : Option Bit) (v : Bit) : ε ≤ mirrorWagerWeight ε a v := by
    unfold mirrorWagerWeight
    cases a with
    | none => split <;> norm_num [mirrorWagerZero] <;> linarith
    | some a => simp only [mirrorWagerZero]; split <;> split <;> linarith
  change (1/2:ℝ)^(t+1) ≤ (mirrorWagerWeight ε _ _ : ℝ)
  let e : ℚ := ε
  have hcast : (e:ℝ)=(1/2:ℝ)^(t+1) := by
    push_cast [e]
    norm_num
  have hreal (a : Option Bit) (b : Bit) :
      (1/2:ℝ)^(t+1) ≤ (mirrorWagerWeight ε a b:ℝ) := by
    have H : (e:ℝ) ≤ (mirrorWagerWeight ε a b:ℝ) :=
      (Rat.cast_le (K:=ℝ)).2 (h a b)
    exact hcast ▸ H
  exact hreal _ _

/-- Assemble a finite succession of complete reflected stages in the
same literal snapshot word. No relations between distinct trace words
are needed. -/
theorem mirrorEndpoint_window (u : ℕ → Word) (J₀ : ℕ)
    (hd : ∀ J≥J₀, k ∣ (u (J+1)).length) (W : Word)
    (D : ℕ) (hW : W=stageJoin (fun j => mirror (u j)) (J₀+D))
    (s : List (MirrorMacroBlock k)) (hs : reducedMirrorStack macroWordReverse s)
    (hinit : (G).toPushdown.control.trace W (stageJoin (fun j => mirror (u j)) J₀).length =
      some (ENC (⟨0,hk⟩,fun _ => 0) s,(stageJoin (fun j => mirror (u j)) J₀).length)) :
    ∃ q, W.length=(stageJoin (fun j => mirror (u j)) J₀).length+2*q*k ∧
      (1/2:ℝ)^((t+1)*(stageJoin (fun j => mirror (u j)) J₀).length+(k+t+1)*q) ≤
        (G).wordMass W := by
  let st := fun j => mirror (u j)
  let H := fun J => (stageJoin st J).length
  have hwin (d : ℕ) (hD : d≤D) :
      ∃ q, H (J₀+d)=H J₀+2*q*k ∧
        (G).toPushdown.control.trace W (H (J₀+d)) =
          some (ENC (⟨0,hk⟩,fun _ => 0) s,H (J₀+d)) ∧
        (1/2:ℝ)^((k+t+1)*q) ≤ mirrorLiteralSlice G W (H J₀) (2*q*k) := by
    induction d with
    | zero =>
      exact ⟨0,by simp,by simpa only [Nat.add_zero] using hinit,
        by rw [show 2*0*k=0 by simp, Nat.mul_zero,pow_zero,mirrorLiteralSlice,Fin.prod_univ_zero]⟩
    | succ d ih =>
      obtain ⟨q,hq,htr,hp⟩ := ih (by omega)
      obtain ⟨v,hv⟩ := hd (J₀+d) (by omega)
      have huv : (u (J₀+d+1)).length=v*k := hv.trans (Nat.mul_comm _ _)
      let l := mirrorHalfMacros (u (J₀+d+1)) k v
      have hl : (l++reflectedMacros macroWordReverse l).length=2*v :=
        mirrorHalfMacros_length _ _ _
      have hS : H (J₀+(d+1))=H (J₀+d)+2*v*k := by
        change (stageJoin st (J₀+d+1)).length = _
        rw [stageJoin_succ,List.length_append]
        simp only [st,mirror,List.length_append,List.length_reverse,huv,H]
        ring
      obtain ⟨tail,htail⟩ := stageJoin_extends st (show J₀+(d+1)≤J₀+D by omega)
      have hsplit : W=stageJoin st (J₀+d)++mirror (u (J₀+d+1))++tail := by
        rw [hW,htail]
        change stageJoin st (J₀+d+1) ++ tail = _
        rw [stageJoin_succ]
      have hb : ∀ (j : Fin (l++reflectedMacros macroWordReverse l).length) (i : Fin k),
          W[H (J₀+d)+j.val*k+i.val]? =
            some ((l++reflectedMacros macroWordReverse l).get j i) :=
        mirrorHalfMacros_stage_cell _ W _ _ k v huv hsplit
      have hnext := mirrorMacroGambler_trace_reflected_stage k hk phase ε he hle τ
        W l (H (J₀+d)) s hs hb htr
      have hbudget := mirrorLiteralSlice_reflected_dyadic t hk phase he hle τ
        W (H (J₀+d)) l s hs hb htr
      have hlen : l.length=v := List.length_ofFn
      rw [hl] at hnext
      rw [hl,hlen] at hbudget
      have hsum : 2*(q+v)*k=2*q*k+2*v*k := by ring
      refine ⟨q+v,by rw [hS,hq,hsum,Nat.add_assoc],
        by rw [hS]; exact hnext,?_⟩
      rw [hsum,mirrorLiteralSlice_add,← hq,Nat.mul_add,pow_add]
      exact mul_le_mul hp hbudget (by positivity) ((by positivity : (0:ℝ)≤(1/2)^((k+t+1)*q)).trans hp)
  obtain ⟨q,hq,_,hp⟩ := hwin D le_rfl
  have hw : W.length=H J₀+2*q*k := by rw [hW]; exact hq
  refine ⟨q,hw,?_⟩
  have hstart := mirrorEndpoint_floor t hk phase he hle τ W 0 (H J₀) (by omega)
  rw [mirrorLiteralSlice_wordMass _ _ (mirrorMacroGambler_defined k hk phase ε he hle τ W),
    hw,mirrorLiteralSlice_add,Nat.zero_add,pow_add]
  exact mul_le_mul hstart hp (by positivity) ((by positivity : (0:ℝ)≤(1/2)^((t+1)*H J₀)).trans hstart)
end

end
end Agafonov.Algthermo.Storage
