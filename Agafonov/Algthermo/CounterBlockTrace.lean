import Agafonov.Algthermo.CounterClipping
import Agafonov.Algthermo.FiniteTurnSnapshots

namespace Agafonov.Algthermo.Storage

namespace Control

variable {C : Type}

/-- One defined step preserves the input rank or increments it by one. -/
private theorem trace_rank_step (M : Control C) (w : Word)
    {t r s : ℕ} {a b : C}
    (ha : M.trace w t = some (a,r))
    (hb : M.trace w (t+1) = some (b,s)) :
    s = r ∨ s = r+1 := by
  cases hs : M.silent a with
  | true =>
      cases ht : M.advance a none with
      | none => simp [Control.trace,ha,hs,ht] at hb
      | some d =>
          have h : (d,r) = (b,s) := by
            simpa [Control.trace,ha,hs,ht] using hb
          exact Or.inl (congrArg Prod.snd h).symm
  | false =>
      cases he : w[r]? with
      | none => simp [Control.trace,ha,hs,he] at hb
      | some bit =>
          cases ht : M.advance a (some bit) with
          | none => simp [Control.trace,ha,hs,he,ht] at hb
          | some d =>
              have h : (d,r+1) = (b,s) := by
                simpa [Control.trace,ha,hs,he,ht] using hb
              exact Or.inr (congrArg Prod.snd h).symm

/-- Separate an interval into its completed read steps and its last
silent stretch. All rank differences refer to the same actual run. -/
private theorem bounded_interval_decomposition (M : Control C)
    (c : ℕ) (hc : M.Bounded c) (w : Word)
    (t r : ℕ) (a : C) (ha : M.trace w t = some (a,r)) :
    ∀ n (b : C) s, M.trace w (t+n) = some (b,s) →
      r ≤ s ∧ ∃ j ≤ n, ∃ d : C,
        M.trace w (t+j) = some (d,s) ∧
        j ≤ (c+1)*(s-r) ∧ n-j ≤ c := by
  intro n
  induction n with
  | zero =>
      intro b s hb
      have h : (a,r) = (b,s) := Option.some.inj (ha.symm.trans hb)
      have hrs : r = s := congrArg Prod.snd h
      subst s
      refine ⟨le_rfl,0,le_rfl,a,ha,?_ ,?_⟩
      · simp
      · simp
  | succ n ih =>
      intro b s hb
      obtain ⟨d,u,hd⟩ := trace_exists_before M w
        (s := t+n) (t := t+(n+1)) (by omega) hb
      obtain ⟨hru,j,hjn,e,he,hj,hgap⟩ := ih d u hd
      have hb' : M.trace w (t+n+1) = some (b,s) := by
        simpa only [Nat.add_assoc] using hb
      rcases trace_rank_step M w hd hb' with hsu | hsu
      · subst s
        have hend : M.trace w (t+j+(n+1-j)) = some (b,u) := by
          rw [show t+j+(n+1-j) = t+(n+1) by omega]
          exact hb
        have htail : n+1-j ≤ c :=
          hc w (t+j) (n+1-j) e b u he hend
        exact ⟨hru,j,by omega,e,he,hj,htail⟩
      · have hrs : r ≤ s := by omega
        have hsub : s-r = (u-r)+1 := by omega
        refine ⟨hrs,n+1,le_rfl,b,hb,?_,?_⟩
        · rw [hsub,Nat.mul_succ]
          omega
        · simp

/-- A defined interval with k additional reads has at most k+1
silent stretches. The same bound applies at either snapshot timing. -/
theorem bounded_trace_interval (M : Control C)
    (c : ℕ) (hc : M.Bounded c) (w : Word)
    (t n r s : ℕ) (a b : C)
    (ha : M.trace w t = some (a,r))
    (hb : M.trace w (t+n) = some (b,s)) :
    r ≤ s ∧ n ≤ (c+1)*(s-r)+c := by
  obtain ⟨hrs,j,hjn,d,hd,hj,hgap⟩ :=
    bounded_interval_decomposition M c hc w t r a ha n b s hb
  exact ⟨hrs,by omega⟩

/-- Any two defined snapshots k reads apart, with k positive, are
chronologically ordered and have the required uniform step horizon. -/
theorem bounded_snapshot_gap (M : Control C) (c : ℕ)
    (hc : M.Bounded c) (w : Word) (τ : Timing)
    (r k t u : ℕ) (hk : 0 < k)
    (ht : M.atSnapshot τ w r t)
    (hu : M.atSnapshot τ w (r+k) u) :
    t ≤ u ∧ u-t ≤ (c+1)*(k+1) := by
  obtain ⟨a,ha,_⟩ := ht
  obtain ⟨b,hb,_⟩ := hu
  have htu : t ≤ u := by
    by_cases h : t ≤ u
    · exact h
    · have hle : u ≤ t := by omega
      have ha' : M.trace w (u+(t-u)) = some (a,r) := by
        rwa [Nat.add_sub_of_le hle]
      have hbad := (bounded_trace_interval M c hc w u (t-u)
        (r+k) r b a hb ha').1
      omega
  have hb' : M.trace w (t+(u-t)) = some (b,r+k) := by
    rwa [Nat.add_sub_of_le htu]
  have hlen := (bounded_trace_interval M c hc w t (u-t)
    r (r+k) a b ha hb').2
  rw [show r+k-r = k by omega] at hlen
  refine ⟨htu,?_⟩
  rw [Nat.mul_succ]
  omega

end Control

/-- Change only the initial configuration of a counter controller. -/
def counterStartControl {m : ℕ} (M : CounterMachine m)
    (q : Fin M.states) (v : Fin m → ℕ) :
    Control (Fin M.states × (Fin m → ℕ)) :=
  { M.control with initial := (q,v) }

/-- A successful bounded update of the first configuration induces
the same state transition in an agreeing configuration. -/
private theorem counterAdvance_of_agreement {m : ℕ}
    (M : CounterMachine m) (D : ℕ) (hD : M.bound ≤ D)
    (q p : Fin M.states) (v v' u : Fin m → ℕ)
    (h : counterAgreement D v v') (a : Option Bit)
    (ha : M.control.advance (q,v) a = some (p,u)) :
    ∃ u', M.control.advance (q,v') a = some (p,u') ∧
      counterAgreement (D-M.bound) u u' := by
  rcases counterMachine_advance_agree M D hD q v v' h a with
    ⟨hn,_⟩ | ⟨p',s,s',hs,hs',hag⟩
  · rw [ha] at hn
    cases hn
  · have H : (p',s) = (p,u) := Option.some.inj (hs.symm.trans ha)
    have hp : p' = p := congrArg Prod.fst H
    have hv : s = u := congrArg Prod.snd H
    subst p'
    subst s
    exact ⟨s',hs',hag⟩

/-- Agreement of starting counters propagates along every defined
local trace, preserving the control state and the consumed rank. -/
theorem counterStartTrace_agreement {m : ℕ}
    (M : CounterMachine m) (D : ℕ) (q : Fin M.states)
    (v v' : Fin m → ℕ) (h : counterAgreement D v v') (w : Word) :
    ∀ t (p : Fin M.states) (u : Fin m → ℕ) r,
      M.bound*t ≤ D →
      (counterStartControl M q v).trace w t = some ((p,u),r) →
      ∃ u', (counterStartControl M q v').trace w t = some ((p,u'),r) ∧
        counterAgreement (D-M.bound*t) u u' := by
  let A := counterStartControl M q v
  let B := counterStartControl M q v'
  change ∀ t p u r, M.bound*t ≤ D →
    A.trace w t = some ((p,u),r) →
    ∃ u', B.trace w t = some ((p,u'),r) ∧
      counterAgreement (D-M.bound*t) u u'
  intro t
  induction t with
  | zero =>
      intro p u r _ ht
      change some ((q,v),0) = some ((p,u),r) at ht
      obtain ⟨hc,hr⟩ := Prod.mk.inj (Option.some.inj ht)
      obtain ⟨hq,hv⟩ := Prod.mk.inj hc
      subst p
      subst u
      subst r
      exact ⟨v',rfl,by simpa only [mul_zero,Nat.sub_zero] using h⟩
  | succ t ih =>
      intro p u r htime ht
      have hbudget : M.bound*t+M.bound ≤ D := by
        simpa only [Nat.mul_succ] using htime
      have hprior : M.bound*t ≤ D := by omega
      have hremain : M.bound ≤ D-M.bound*t := by omega
      cases hp : A.trace w t with
      | none => simp [Control.trace,hp] at ht
      | some cr =>
          rcases cr with ⟨⟨a,s⟩,j⟩
          obtain ⟨s',hp',hag⟩ := ih a s j hprior hp
          have hsil : A.silent (a,s) = B.silent (a,s') :=
            counterMachine_silent_agree M (D-M.bound*t) a s s' hag
          have hmove (letter : Option Bit) (d : Fin M.states)
              (z : Fin m → ℕ)
              (hz : A.advance (a,s) letter = some (d,z)) :
              ∃ z', B.advance (a,s') letter = some (d,z') ∧
                counterAgreement (D-M.bound*t-M.bound) z z' :=
            counterAdvance_of_agreement M (D-M.bound*t) hremain
              a d s s' z hag letter hz
          cases hs : A.silent (a,s) with
          | true =>
              have hs' : B.silent (a,s') = true := hsil.symm.trans hs
              cases hm : A.advance (a,s) none with
              | none => simp [Control.trace,hp,hs,hm] at ht
              | some out =>
                  rcases out with ⟨d,z⟩
                  have H : ((d,z),j) = ((p,u),r) := by
                    simpa [Control.trace,hp,hs,hm] using ht
                  obtain ⟨hc,hr⟩ := Prod.mk.inj H
                  obtain ⟨hd,hz⟩ := Prod.mk.inj hc
                  subst p
                  subst u
                  subst r
                  obtain ⟨z',hm',hz'⟩ := hmove none d z hm
                  refine ⟨z',?_,?_⟩
                  · simp [Control.trace,hp',hs',hm']
                  · simpa only [Nat.mul_succ,Nat.sub_sub] using hz'
          | false =>
              have hs' : B.silent (a,s') = false := hsil.symm.trans hs
              cases hb : w[j]? with
              | none => simp [Control.trace,hp,hs,hb] at ht
              | some bit =>
                  cases hm : A.advance (a,s) (some bit) with
                  | none => simp [Control.trace,hp,hs,hb,hm] at ht
                  | some out =>
                      rcases out with ⟨d,z⟩
                      have H : ((d,z),j+1) = ((p,u),r) := by
                        simpa [Control.trace,hp,hs,hb,hm] using ht
                      obtain ⟨hc,hr⟩ := Prod.mk.inj H
                      obtain ⟨hd,hz⟩ := Prod.mk.inj hc
                      subst p
                      subst u
                      subst r
                      obtain ⟨z',hm',hz'⟩ := hmove (some bit) d z hm
                      refine ⟨z',?_,?_⟩
                      · simp [Control.trace,hp',hs',hb,hm']
                      · simpa only [Nat.mul_succ,Nat.sub_sub] using hz'

/-- Clipping at the total decrement budget preserves the state, rank,
and all positivity bits at every defined time in the horizon. -/
theorem counterStartTrace_clip {m : ℕ}
    (M : CounterMachine m) (T : ℕ) (q : Fin M.states)
    (v : Fin m → ℕ) (w : Word) (t : ℕ) (ht : t ≤ T)
    (p : Fin M.states) (u : Fin m → ℕ) (r : ℕ)
    (h : (counterStartControl M q v).trace w t = some ((p,u),r)) :
    ∃ u', (counterStartControl M q (counterClip (M.bound*T) v)).trace w t =
      some ((p,u'),r) ∧ signs u = signs u' := by
  obtain ⟨u',hu',hag⟩ := counterStartTrace_agreement M
    (M.bound*T) q v (counterClip (M.bound*T) v)
    (counterAgreement_clip (M.bound*T) v) w t p u r
    (Nat.mul_le_mul_left M.bound ht) h
  exact ⟨u',hu',counterAgreement_signs _ u u' hag⟩

/-- Undefined local runs agree throughout the same bounded horizon.
The argument uses symmetry of threshold agreement, not termination. -/
theorem counterStartTrace_none_iff {m : ℕ}
    (M : CounterMachine m) (D : ℕ) (q : Fin M.states)
    (v v' : Fin m → ℕ) (h : counterAgreement D v v')
    (w : Word) (t : ℕ) (ht : M.bound*t ≤ D) :
    (counterStartControl M q v).trace w t = none ↔
      (counterStartControl M q v').trace w t = none := by
  have hsym : counterAgreement D v' v := by
    intro i
    rcases h i with he | ⟨hv,hw⟩
    · exact Or.inl he.symm
    · exact Or.inr ⟨hw,hv⟩
  constructor
  · intro hn
    cases hp : (counterStartControl M q v').trace w t with
    | none => rfl
    | some cr =>
        rcases cr with ⟨⟨p,u⟩,r⟩
        obtain ⟨u',hu',_⟩ :=
          counterStartTrace_agreement M D q v' v hsym w t p u r ht hp
        rw [hn] at hu'
        cases hu'
  · intro hn
    cases hp : (counterStartControl M q v).trace w t with
    | none => rfl
    | some cr =>
        rcases cr with ⟨⟨p,u⟩,r⟩
        obtain ⟨u',hu',_⟩ :=
          counterStartTrace_agreement M D q v v' h w t p u r ht hp
        rw [hn] at hu'
        cases hu'

end Agafonov.Algthermo.Storage

#print axioms Agafonov.Algthermo.Storage.Control.bounded_trace_interval
#print axioms Agafonov.Algthermo.Storage.Control.bounded_snapshot_gap
#print axioms Agafonov.Algthermo.Storage.counterStartTrace_agreement
#print axioms Agafonov.Algthermo.Storage.counterStartTrace_clip
#print axioms Agafonov.Algthermo.Storage.counterStartTrace_none_iff
