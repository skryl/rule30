import Rule30.ForwardLoomB75QuartetInstall

namespace Rule30.ForwardLoom.B75.Quartet
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

open Strike (pin alarm)

abbrev Wire := Nat → Prop
def Grid (u : Wire) := ∀t,u t → 524288 ∣ t
def date (i : Nat) := 19+524288*i

open Classical in
noncomputable def tap (u : Wire) (t : Nat) := decide (u t)

theorem tapped (u : Wire) (t : Nat) : tap u t=true ↔ u t := by
  classical
  rw [tap,decide_eq_true_eq]

noncomputable def drive (x : Row) (u : Wire) : Nat → Row
  | 0 => x
  | t+1 =>
    let y := drive x u t
    Rule30.step (if 19≤t ∧ tap u (t-19)=true then pin y true else y)

noncomputable def state (u : Wire) : Nat → Label
  | 0 => 0
  | k+1 => next (timer k) (state u k) (tap u (524288*k))

def reports (u : Wire) (k : Nat) :=
  report (timer k) (state u k) (tap u (524288*k))

variable {x : Row} {u : Wire} {m : Label} {k t : Nat}

theorem preface (x : Row) (u : Wire) (l : t≤19) : drive x u t=run x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [drive,ih (by omega),run]
    rw [if_neg (by omega)]

theorem inline (g : Ready (drive x u (date k)) k m) :
    drive x u (date k+1)=Rule30.step (pin (drive x u (date k)) (tap u (524288*k))) := by
  rw [drive]
  rw [show date k-19=524288*k by unfold date;omega]
  cases tap u (524288*k)
  · rw [if_neg (by simp),Contact.quiet g]
  rw [if_pos ⟨by unfold date;omega,rfl⟩]

theorem noPulse (h : Grid u) (l : 0<t) (a : t<524288) :
    ¬u (524288*k+t) := by
  intro e
  obtain ⟨n,w⟩ := h _ e
  omega

theorem interval (h : Grid u) (g : Ready (drive x u (date k)) k m)
    (l : 0<t) (a : t≤524288) :
    drive x u (date k+t)=run (pin (drive x u (date k)) (tap u (524288*k))) t := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    by_cases p : t=0
    · subst t;exact inline g
    have s := noPulse (k:=k) h (t:=t) (by omega) (by omega)
    rw [show date k+t.succ=date k+t+1 by omega,drive,run]
    rw [show date k+t-19=524288*k+t by unfold date;omega,if_neg (fun e => s ((tapped ..).mp e.2)),
      ih (by omega) (by omega)]

theorem ready (h : Grid u) (g : Base x 0 0) (k : Nat) :
    Ready (drive x u (date k)) k (state u k) := by
  induction k with
  | zero =>
    rw [preface x u (by unfold date;omega)]
    exact g.contact
  | succ k ih =>
    rw [show date (k+1)=date k+524288 by unfold date;omega,
      interval h ih (by decide) (by decide),state]
    exact ih.step _

theorem single (h : Grid u) (g : Base x 0 0) (k : Nat) :
    let y := drive x u (date k)
    y (-8)=false ∧ pin y true (-8)=true ∧ ∀j : Int,j≠ -8 → pin y true j=y j :=
  ⟨Contact.native (ready h g k),rfl,fun _ e => if_neg e⟩

theorem contactTest (h : Grid u) (g : Base x 0 0) (k t : Nat) (l : t<524288) :
    alarm.fires (drive x u (date k+t)) ↔ t=959 ∧ reports u k := by
  have c := ready h g k
  by_cases e : t=0
  · rw [e,Nat.add_zero]
    have a := c.allTicks false 0 (by decide)
    rw [Contact.quiet c] at a
    exact iff_of_false (fun w => (by have := (a.mp w).1;omega)) (by omega)
  rw [interval h c (by omega) (by omega)]
  exact c.allTicks _ _ l

theorem allTicks (h : Grid u) (g : Base x 0 0) (t : Nat) :
    alarm.fires (drive x u t) ↔ ∃k,t=524288*k+978 ∧ reports u k := by
  constructor
  · intro a
    by_cases l : t<19
    · rw [preface x u (by omega)] at a
      exact False.elim (g.early l a)
    let k := (t-19)/524288
    let r := (t-19)%524288
    have e : t=date k+r := by unfold date k r;omega
    rw [e] at a
    obtain ⟨p,q⟩ := (contactTest h g k r (by unfold r;omega)).mp a
    exact ⟨k,by unfold date at e;omega,q⟩
  rintro ⟨k,rfl,p⟩
  rw [show 524288*k+978=date k+959 by unfold date;omega,contactTest h g _ _ (by decide)]
  exact ⟨rfl,p⟩

end Rule30.ForwardLoom.B75.Quartet
