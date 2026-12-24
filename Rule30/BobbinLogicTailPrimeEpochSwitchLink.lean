import Rule30.Basic

/-!
Trace a new difference in two Rule 30 computations back to an earlier
write. The chosen predecessor differs between the two executions.
On both executions its current bit equals the OR presented to the
target. The other OR input need not agree. This is a two-run statement
and makes no assumption about an intervention during evolution.
-/
namespace Rule30.WriteChain

set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Initial alternative, tick, ray. Rays increase toward the west. -/
abbrev Wave := Bool → Nat → Nat → Bool

def Follows (w : Wave) :=
  ∀c t j,w c (t+1) (j+2)=localRule (w c t (j+2)) (w c t (j+1)) (w c t j)

def Diff (w : Wave) (t j : Nat) := w false t j≠w true t j

structure Event where
  ray : Nat
  tick : Nat

def Live (w : Wave) (e : Event) (t : Nat) :=
  e.tick≤t ∧ ∀u,e.tick≤u → u≤t → Diff w u e.ray

/-- The target has the same old value in both runs. Each run XORs
    its old value with the predecessor's bit. The difference on the
    predecessor survives from its own writing tick until this use. -/
structure Link (w : Wave) (e : Event) (j t : Nat) : Prop where
  moves : e.ray<j ∧ j≤e.ray+2
  kept : Live w e t
  common : w false t j=w true t j
  uses : ∀c,w c (t+1) j=(w c t j ^^ w c t e.ray)

inductive Path (w : Wave) (pin : Nat) : List Event → Event → Prop
  | root (h : Diff w 0 pin) : Path w pin [] ⟨pin,0⟩
  | write {events : List Event} {e : Event} {j t : Nat}
      (past : Path w pin events e) (link : Link w e j t) :
      Path w pin (e::events) ⟨j,t+1⟩

variable {w : Wave} {j t pin : Nat} {e : Event} {events : List Event}

theorem Link.written (h : Link w e j t) : Diff w (t+1) j := by
  have d := h.kept.2 t h.kept.1 (by omega)
  rw [Diff,h.uses,h.uses,h.common]
  exact fun q => d (Bool.xor_right_inj.mp q)

theorem Link.mask (h : Link w e j t) :
    ∃sign,∀c,w c t e.ray=(w c e.tick e.ray ^^ sign) ∧
      w c (t+1) j=(w false t j ^^ (w c e.tick e.ray ^^ sign)) := by
  let sign := w false e.tick e.ray ^^ w false t e.ray
  have eq (c : Bool) : w c t e.ray=(w c e.tick e.ray ^^ sign) := by
    cases c
    · simp [sign,←Bool.xor_assoc]
    exact (show ∀a b c d : Bool,a≠b → c≠d → d=(b ^^ (a ^^ c))
      by decide) _ _ _ _ (h.kept.2 _ (Nat.le_refl _) h.kept.1)
        (h.kept.2 _ h.kept.1 (Nat.le_refl _))
  refine ⟨sign,fun c => ⟨eq c,?_⟩⟩
  rw [h.uses,eq]
  cases c
  · rfl
  rw [h.common]

theorem Path.written (h : Path w pin events e) : Diff w e.tick e.ray := by
  cases h with
  | root h => exact h
  | write _ link => exact link.written

theorem Path.bounds (h : Path w pin events e) :
    pin+events.length≤e.ray ∧ e.ray≤pin+2*events.length ∧ events.length≤e.tick := by
  induction h with
  | root h => simp
  | write _ link ih =>
    have := link.moves
    have := link.kept.1
    simp only [List.length_cons]
    omega

private theorem incoming (h : Follows w) (g : Diff w (t+1) j)
    (b : 2≤j) (a : w false t j=w true t j) :
    ∃r,r<j ∧ j≤r+2 ∧ Diff w t r ∧
      ∀c,w c (t+1) j=(w c t j ^^ w c t r) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le b
  rw [Nat.add_comm] at hk
  subst j
  have z : (w false t (k+1) || w false t k)≠(w true t (k+1) || w true t k) := by
    intro q
    apply g
    rw [h,h,localRule,localRule,a,q]
  have pair : ∀a b c d : Bool,(a || b)≠(c || d) →
      (a≠c ∧ (a || b)=a ∧ (c || d)=c) ∨ (b≠d ∧ (a || b)=b ∧ (c || d)=d) := by decide
  rcases pair _ _ _ _ z with ⟨d,u,v⟩|⟨d,u,v⟩
  · refine ⟨k+1,by omega,by omega,d,fun c => ?_⟩
    rw [h,localRule]
    cases c
    · rw [u]
    rw [v]
  refine ⟨k,by omega,by omega,d,fun c => ?_⟩
  rw [h,localRule]
  cases c
  · rw [u]
  rw [v]

/-- Every live difference descends from the single input pin. -/
theorem history (h : Follows w)
    (initial : ∀j,Diff w 0 j → j=pin) (safe : ∀t j,Diff w t j → 2≤j)
    (g : Diff w t j) :
    ∃events e,e.ray=j ∧ Path w pin events e ∧ Live w e t := by
  induction t generalizing j with
  | zero =>
    have l := initial j g
    subst j
    exact ⟨[],⟨pin,0⟩,rfl,.root g,by
      refine ⟨Nat.le_refl _,fun u _ v => ?_⟩
      rw [show u=0 by omega];exact g⟩
  | succ t ih =>
    by_cases same : w false t j=w true t j
    · obtain ⟨r,l,b,d,q⟩ := incoming h g (safe _ _ g) same
      obtain ⟨events,e,rfl,past,kept⟩ := ih d
      exact ⟨e::events,⟨j,t+1⟩,rfl,.write past ⟨⟨l,b⟩,kept,same,q⟩,by
        refine ⟨Nat.le_refl _,fun u a b => ?_⟩
        dsimp only at a
        rw [show u=t+1 by omega];exact g⟩
    obtain ⟨events,e,rfl,past,kept⟩ := ih same
    refine ⟨events,e,rfl,past,⟨Nat.le_succ_of_le kept.1,fun u a b => ?_⟩⟩
    by_cases q : u=t+1
    · rw [q];exact g
    exact kept.2 _ a (by omega)

end Rule30.WriteChain
