import Rule30.TrackStackStride

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)

/-- One incoming packet before the requested high-order return, ask
the preceding stage to count its last group of eight inputs.
A non-root stage relays the request on input seven. -/
inductive Last (c B : Nat) : Line → Nat → Nat → Prop where
  | tip {L : Line} {m t : Nat} (l : B=m+1) (g : Count L c m t) :
      Last c B L 0 t
  | pass {L : Line} {n s t : Nat} (v : Last c B (divide L c) n s)
      (x : Count L s 7 t) : Last c B L (n+1) t

def Wait (L : Line) (c n B a : Nat) :=
  ∃t,Last c B L n t ∧ First L (t+1) a

variable {L : Line} {c F n B s t a : Nat}

theorem Last.unique (x : Last c B L n s) (y : Last c B L n t) : s=t := by
  induction x generalizing t with
  | tip l g =>
    cases y with
    | tip v z =>
      have f := Nat.succ.inj (v.symm.trans l)
      subst_vars;exact g.unique z
  | pass _ x ih =>
    cases y with
    | pass v z =>
      have := ih v;subst_vars;exact x.unique z

theorem Wait.unique (x : Wait L c n B s) (y : Wait L c n B t) : s=t := by
  obtain ⟨_,v,f⟩ := x
  obtain ⟨_,w,g⟩ := y
  have := v.unique w;subst_vars
  exact f.unique g

theorem last (g : Stride L c F) (l : 0<B) (n : Nat) :
    ∃t,Last c B L n t ∧ c≤t ∧ F∣t-c ∧ t+F=c+F*(8^n*B) := by
  induction n generalizing L F with
  | zero =>
    cases B with
    | zero => omega
    | succ b =>
      refine ⟨_,.tip rfl (g.base b),Nat.le_add_right _ _,?_,?_⟩
      · rw [Nat.add_sub_cancel_left];exact Nat.dvd_mul_right _ _
      rw [Nat.pow_zero,Nat.one_mul,Nat.mul_succ,Nat.add_assoc]
  | succ n ih =>
    obtain ⟨s,x,w,r,z⟩ := ih g.divided
    have q : F∣s-c := Nat.dvd_trans (Nat.dvd_mul_right _ _) r
    have v := g.nth w q 7
    refine ⟨_,.pass x v,by omega,?_,?_⟩
    · rw [show s+F*7-c=s-c+F*7 by omega]
      exact Nat.dvd_add q (Nat.dvd_mul_right _ _)
    rw [Nat.pow_succ,Nat.mul_comm (8^n),Nat.mul_assoc 8,←Nat.mul_assoc F]
    omega

theorem wait (g : Stride L c F) (l : 0<B) :
    Wait L c n B a ↔ a=c+F*(8^n*B) := by
  obtain ⟨s,v,w,r,z⟩ := last g l n
  have q : Wait L c n B (s+F) := ⟨s,v,g.again w r⟩
  exact ⟨fun x => (x.unique q).trans z,fun e => by rw [e,←z];exact q⟩

end Rule30.TrackStack
