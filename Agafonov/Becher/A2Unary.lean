module
public import Agafonov.Becher.A2Compression
public import Agafonov.Becher.Bch22Ratios
public import Agafonov.Becher.Bch54RecordInjection
@[expose] public section

/-!
# Unary records and accepted streams

Becher and Heiber, TCS 477 (2013), §2.2, D2–D4 and the
cross-paper compatibility D8. One enabled unary step reads exactly
one letter; undefined transitions remain undefined.
-/

namespace Agafonov.Becher.A2

open Filter
open scoped ENNReal BigOperators

/-- The finite runner composes successful records and appends output. -/
private theorem unary_append {a : ℕ} (M : Transducer a 1)
    (p : Fin M.size) (u v : List (Fin a)) :
    unaryRunFrom M p (u ++ v) =
      (unaryRunFrom M p u).bind (fun r =>
        (unaryRunFrom M r.1 v).map (fun s => (s.1, r.2 ++ s.2))) := by
  induction u generalizing p with
  | nil =>
      change unaryRunFrom M p v =
        (unaryRunFrom M p v).map (fun s => (s.1, [] ++ s.2))
      cases unaryRunFrom M p v <;> rfl
  | cons x u ih =>
      simp only [List.cons_append, unaryRunFrom]
      cases h : unaryStep M p x with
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

private theorem prefix_succ_word {α : Type} (x : ℕ → α) (t : ℕ) :
    prefixList x (t+1) = prefixList x t ++ [x t] := by
  have hs : prefixList (fun i => x (t+i)) 1 = [x t] := by
    simp [prefixList]
  rw [prefix_add, hs]

private def unaryConfig {a : ℕ} (M : Transducer a 1) (t : ℕ)
    (r : Fin M.size × List (Fin a)) : Config M :=
  ⟨r.1, fun _ => t, r.2⟩

private theorem unary_next {a : ℕ} (M : Transducer a 1)
    (x : ℕ → Fin a) (t : ℕ) (r : Fin M.size × List (Fin a)) :
    M.next (input1 x) (unaryConfig M t r) =
      ((unaryRunFrom M r.1 [x t]).map
        (fun s => (s.1, r.2 ++ s.2))).map (unaryConfig M (t+1)) := by
  change (unaryStep M r.1 (x t)).map (fun s =>
    (⟨s.1, fun j => if j ∈ M.mask r.1 then t+1 else t, r.2 ++ s.2⟩ :
      Config M)) = _
  cases h : unaryStep M r.1 (x t) with
  | none => simp [unaryRunFrom, h]
  | some z =>
      have hs : (M.step r.1 (fun _ => x t)).isSome := by
        change (unaryStep M r.1 (x t)).isSome
        rw [h]; rfl
      obtain ⟨i, hi⟩ := M.mask_nonempty r.1 (fun _ => x t) hs
      have hm (j : Fin 1) : j ∈ M.mask r.1 := by
        rw [Subsingleton.elim j i]
        exact hi
      simp [unaryRunFrom, h, hm, unaryConfig]

private theorem unary_config_map {a : ℕ} (M : Transducer a 1)
    (x : ℕ → Fin a) (t : ℕ) :
    M.config (input1 x) t =
      (unaryRunFrom M M.start (prefixList x t)).map (unaryConfig M t) := by
  induction t with
  | zero => simp [Transducer.config, Transducer.init, unaryConfig]
  | succ t ih =>
      rw [Transducer.config, ih, prefix_succ_word, unary_append]
      cases unaryRunFrom M M.start (prefixList x t) with
      | none => rfl
      | some r => exact unary_next M x t r

/-- The unary run's cursor equals the read rank (D2/D8). -/
theorem unaryRunCorrespondenceStatement_holds : unaryRunCorrespondenceStatement := by
  intro a _ha M x t c
  rw [unary_config_map]
  constructor
  · intro hc
    generalize hr : unaryRunFrom M M.start (prefixList x t) = result at hc ⊢
    cases result with
    | none => cases hc
    | some r =>
        have he : unaryConfig M t r = c := Option.some.inj hc
        subst c
        rcases r with ⟨p,w⟩
        exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨hr,hp⟩
    rw [hr]
    have he : unaryConfig M t (c.state,c.out) = c := by
      cases c with
      | mk s pos out =>
          change ∀ i : Fin 1, pos i = t at hp
          have hv : (fun _ : Fin 1 => t) = pos := funext (fun i => (hp i).symm)
          change (⟨s, fun _ => t, out⟩ : Config M) = ⟨s,pos,out⟩
          rw [hv]
    exact congrArg some he

private theorem unary_toA1_from {a q : ℕ} (C : SequentialTable a a 1 q)
    (p : Fin q) (u : List (Fin a)) :
    unaryRunFrom C.toA1 p u =
      some ((C.runFrom p u).1, (C.runFrom p u).2 0) := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
      have hs : unaryStep C.toA1 p x = some ((C.step p x).1, (C.step p x).2 0) := rfl
      change (unaryStep C.toA1 p x).bind (fun z =>
        (unaryRunFrom C.toA1 z.1 u).map (fun r => (r.1, z.2 ++ r.2))) = _
      rw [hs]
      change (unaryRunFrom C.toA1 (C.step p x).1 u).map
        (fun r => (r.1, (C.step p x).2 0 ++ r.2)) = _
      rw [ih]; rfl

private theorem unary_ofA1_from {a : ℕ} (M : Transducer a 1) (h : UnaryTotal M)
    (p : Fin M.size) (u : List (Fin a)) :
    unaryRunFrom M p u =
      some (((ofA1 M h).runFrom p u).1, ((ofA1 M h).runFrom p u).2 0) := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih =>
      let C := ofA1 M h
      have hs : unaryStep M p x = some ((C.step p x).1, (C.step p x).2 0) :=
        by
          have he := Option.eq_some_of_isSome (h p x)
          change unaryStep M p x = some ((unaryStep M p x).get (h p x)) at he
          exact he
      rw [unaryRunFrom, hs]
      change (unaryRunFrom M (C.step p x).1 u).map
        (fun r => (r.1, (C.step p x).2 0 ++ r.2)) = _
      rw [ih]
      change some ((C.runFrom (C.step p x).1 u).1,
          (C.step p x).2 0 ++ (C.runFrom (C.step p x).1 u).2 0) =
        some ((C.runFrom p (x :: u)).1, (C.runFrom p (x :: u)).2 0)
      simp only [SequentialTable.runFrom]

/-- Total unary adapters preserve the finite records in both directions. -/
theorem unaryTotalCompatibilityStatement_holds : unaryTotalCompatibilityStatement := by
  constructor
  · intro a q _ha C u
    exact unary_toA1_from C C.start u
  · intro a _ha M h u
    exact unary_ofA1_from M h M.start u

private def tableConfig {a q : ℕ} (C : SequentialTable a a 1 q)
    (x : ℕ → Fin a) (t : ℕ) : Config C.toA1 :=
  ⟨C.endState (prefixList x t), fun _ => t, C.output (prefixList x t) 0⟩

private theorem table_config {a q : ℕ} (C : SequentialTable a a 1 q)
    (x : ℕ → Fin a) (t : ℕ) :
    C.toA1.config (input1 x) t = some (tableConfig C x t) := by
  rw [unary_config_map]
  refine (congrArg (Option.map (unaryConfig C.toA1 t))
    (unary_toA1_from C C.start (prefixList x t))).trans ?_
  rfl

private theorem one_output_length {a b q : ℕ} (C : SequentialTable a b 1 q)
    (u : List (Fin a)) : C.totalLength u = (C.output u 0).length := by
  simp [SequentialTable.totalLength]

private theorem information_self {a : ℕ} (ha : 2 ≤ a) :
    informationUnit a a = 1 := by
  unfold informationUnit
  apply Real.logb_self_eq_one
  exact_mod_cast (show 1 < a by omega)

/-- For a total unary machine the rate sequences agree, and acceptance
is exactly unbounded output (D4/D8). -/
theorem unaryRateCompatibilityStatement_holds : unaryRateCompatibilityStatement := by
  intro a q ha C x
  constructor
  · unfold Transducer.ratio SequentialTable.streamRate
    apply Filter.liminf_congr
    apply Filter.Eventually.of_forall
    intro t
    rw [table_config]
    change (if t = 0 then 0 else
      ((C.output (prefixList x t) 0).length : ℝ≥0∞) / (t : ℝ≥0∞)) =
      C.prefixRatio ha ha x t
    rw [SequentialTable.prefixRatio, one_output_length, information_self ha,
      ENNReal.ofReal_one, mul_one]
  · constructor
    · intro h N
      obtain ⟨t,c,hc,hn⟩ := h.2.2 N
      have he := Option.some.inj ((table_config C x t).symm.trans hc)
      subst c
      refine ⟨t,?_⟩
      rw [one_output_length]
      exact hn
    · intro h
      refine ⟨?_,?_,?_⟩
      · intro t
        rw [table_config]; rfl
      · intro i N
        exact ⟨N,tableConfig C x N,table_config C x N,le_rfl⟩
      · intro N
        obtain ⟨t,ht⟩ := h N
        refine ⟨t,tableConfig C x t,table_config C x t,?_⟩
        rw [one_output_length] at ht
        exact ht

/-- A finite input followed by an arbitrary infinite suffix. -/
private def prependStream {a : ℕ} (u : List (Fin a)) (z : ℕ → Fin a)
    (i : ℕ) : Fin a :=
  if h : i < u.length then u[i]'h else z (i-u.length)

private theorem prepend_prefix {a : ℕ} (u : List (Fin a)) (z : ℕ → Fin a) :
    prefixList (prependStream u z) u.length = u := by
  unfold prefixList
  calc
    _ = List.ofFn (fun i : Fin u.length => u.get i) := by
      apply congrArg (fun f : Fin u.length → Fin a => List.ofFn f)
      funext i
      exact dite_eq_left i.isLt
    _ = u := by simp

private theorem prepend_suffix {a : ℕ} (u : List (Fin a)) (z : ℕ → Fin a) (i : ℕ) :
    prependStream u z (u.length+i) = z i := by
  unfold prependStream
  rw [dite_eq_right (by omega : ¬ u.length+i < u.length)]
  rw [Nat.add_sub_cancel_left]

private theorem prepend_prefix_add {a : ℕ} (u : List (Fin a)) (z : ℕ → Fin a)
    (n : ℕ) : prefixList (prependStream u z) (u.length+n) = u ++ prefixList z n := by
  rw [prefix_add, prepend_prefix]
  have he : (fun i => prependStream u z (u.length+i)) = z :=
    funext (prepend_suffix u z)
  rw [he]

/-- Equal records give equal output on every common infinite suffix. -/
private theorem equal_record_streams {a q : ℕ} (C : SequentialTable a a 1 q)
    (hall : ∀ x : ℕ → Fin a, C.toA1.Accepts (input1 x))
    (hinj : OneToOne C.toA1) (u v : List (Fin a)) (he : C.record u = C.record v)
    (z : ℕ → Fin a) : prependStream u z = prependStream v z := by
  classical
  let x := prependStream u z
  let x' := prependStream v z
  have hx := C.toA1.acceptedOutput_computes (input1 x) (hall x)
  have hx' := C.toA1.acceptedOutput_computes (input1 x') (hall x')
  let y := acceptedOutput C.toA1 (input1 x) (hall x)
  let y' := acceptedOutput C.toA1 (input1 x') (hall x')
  have hhist (n : ℕ) :
      (tableConfig C x (u.length+n)).out =
        (tableConfig C x' (v.length+n)).out := by
    change C.output (prefixList (prependStream u z) (u.length+n)) 0 =
      C.output (prefixList (prependStream v z) (v.length+n)) 0
    rw [prepend_prefix_add, prepend_prefix_add]
    have hrecord : C.record (u ++ prefixList z n) =
        C.record (v ++ prefixList z n) := by
      change C.runFrom C.start (u ++ prefixList z n) =
        C.runFrom C.start (v ++ prefixList z n)
      rw [C.runFrom_append, C.runFrom_append]
      change C.runFrom C.start u = C.runFrom C.start v at he
      rw [he]
    exact congrArg (fun r : Fin q × (Fin 1 → List (Fin a)) => r.2 0) hrecord
  have hy : y = y' := by
    funext i
    obtain ⟨t,c,hc,hi⟩ := (hall x).2.2 (i+1)
    let s := tableConfig C x (u.length+t)
    let s' := tableConfig C x' (v.length+t)
    have hs : C.toA1.config (input1 x) (u.length+t) = some s :=
      table_config C x _
    have hs' : C.toA1.config (input1 x') (v.length+t) = some s' :=
      table_config C x' _
    have hle : c.out.length ≤ s.out.length :=
      (C.toA1.config_out_prefix (input1 x) (by omega : t ≤ u.length+t) hc hs).length_le
    have hil : i < s.out.length := by omega
    have hout : s.out = s'.out := hhist t
    have hlen : s.out.length = s'.out.length := congrArg List.length hout
    have hp : prefixList y s.out.length = prefixList y' s.out.length := calc
      _ = s.out := (hx.2 _ s hs).symm
      _ = s'.out := hout
      _ = prefixList y' s'.out.length := hx'.2 _ s' hs'
      _ = _ := congrArg (prefixList y') hlen.symm
    have hh := congrArg (fun w : List (Fin a) => w[i]?) hp
    simp only [prefixList, List.getElem?_ofFn, dite_eq_left hil] at hh
    exact Option.some.inj hh
  have hcomp : C.toA1.Computes (input1 x') y := by
    rw [hy]
    exact hx'
  exact hinj x x' y hx hcomp

/-- Two different suffix letters distinguish unequal finite prefixes,
including the case of one word being a proper prefix of the other. -/
private theorem prepend_all_injective {a : ℕ} (ha : 2 ≤ a) (u v : List (Fin a))
    (h : ∀ z : ℕ → Fin a, prependStream u z = prependStream v z) : u = v := by
  let c : Fin a := ⟨0,by omega⟩
  let d : Fin a := ⟨1,by omega⟩
  have hcd : c ≠ d := by
    intro he
    have hh := congrArg Fin.val he
    change 0 = 1 at hh
    omega
  have hle : u.length ≤ v.length := by
    by_contra hn
    have ht : v.length < u.length := by omega
    have hc := congrFun (h (fun _ => c)) v.length
    have hd := congrFun (h (fun _ => d)) v.length
    simp only [prependStream, dite_eq_left ht, dite_eq_right (Nat.lt_irrefl _)] at hc hd
    exact hcd (hc.symm.trans hd)
  have hge : v.length ≤ u.length := by
    by_contra hn
    have ht : u.length < v.length := by omega
    have hc := congrFun (h (fun _ => c)) u.length
    have hd := congrFun (h (fun _ => d)) u.length
    simp only [prependStream, dite_eq_left ht, dite_eq_right (Nat.lt_irrefl _)] at hc hd
    exact hcd (hc.trans hd.symm)
  have hl : u.length = v.length := Nat.le_antisymm hle hge
  calc
    u = prefixList (prependStream u (fun _ => c)) u.length := (prepend_prefix _ _).symm
    _ = prefixList (prependStream v (fun _ => c)) u.length :=
      congrArg (fun x => prefixList x u.length) (h (fun _ => c))
    _ = prefixList (prependStream v (fun _ => c)) v.length :=
      congrArg (prefixList (prependStream v (fun _ => c))) hl
    _ = v := prepend_prefix _ _

/-- D3/D8: everywhere productivity and accepted-stream injection
imply finite-record injection, even for words of different lengths. -/
theorem productiveStreamInjectionStatement_holds : productiveStreamInjectionStatement := by
  intro a q ha C hall hinj u v he
  exact prepend_all_injective ha u v (equal_record_streams C hall hinj u v he)

end Agafonov.Becher.A2
