import Rule30.LampStopOctaveMeterStreamDelay

/-!
Comparison is a physical contact with a following timed route, not an
interpretation of a timestamp. At the next event the ordinary paths
are aligned again. A one-site diagnostic flips that next incoming bit
and prevents every later alarm on the perturbed orbit.
-/
namespace Rule30.LampStop.Octave.Meter.Stream
open HiddenFollow.Phase
open HiddenTile.Relay (put)
open Wander (Cmd space time value)
open Gate (finalPart sign penalty)
open Watch (Pending)

def waitFor (g : Nat) (z : Int) (b : Bool) :=
  time (sign z) (finalPart g z)+(if b=sign z then 0 else penalty g z)
def next (i : Int) (g : Nat) (z : Int) (b : Bool) :=
  i-↑(space (finalPart g z))+↑(waitFor g z b)
def hop (b : Bool) := if b then 871 else 905
def offset (b : Bool) : Int := if b then 323 else 289

def Pass (x : Row) (i : Int) (g : Nat) (z : Int) (b : Bool) :=
  run x (hop b) (i-offset b)=(!b) ∧
  run x (waitFor g z b) (next i g z b)=decide (b=sign z)

def Contact (x : Row) (i : Int) (t g : Nat) (z result : Int) :=
  Path.Report x i t (sign z) ∧
  Pass (run x t) i g z (sign z) ∧
  ∀b,let y := put (run x t) i b
     Pass y i g z b ∧ (detector.eventually y ↔ b=sign z ∧ 0<result)

variable {x : Row} {i : Int} {A B X g T : Nat} {u v : List Event} {d : Bool}

theorem activated (h : Pending x i T (after g X d u v) (sign (level d X u)))
    (c : X≤B) (e : g=size B (u++.check::v)) (b : Bool) :
    Pass (put x i b) i g (level d X u) b := by
  let z := level d X u
  have f := h.set b
  have a := f.live.go (u:=finalPart g z) (v:=compile g v++ending g)
  have r := a.physical.1.raw
  obtain ⟨l,w⟩ := valid d c e
  obtain ⟨y,s⟩ := branch g z l w b
  rw [s,y,show ∀n:Nat,i-519-↑(space (finalPart g z))+↑n+519=i-↑(space (finalPart g z))+↑n
    by intro;omega] at r
  obtain ⟨q,k⟩ := starts g X d u v
  rw [k] at f
  have p := f.live.next.physical.1.raw
  rw [show i-519-↑Cmd.bare.space+↑(Cmd.bare.ticks b)+519=i-offset b by
    cases b <;> simp only [Cmd.space,Cmd.ticks,offset,Bool.false_eq_true,if_false,if_true] <;>
      omega] at p
  exact ⟨p,r⟩

theorem Active.pending (h : Active x A B X d (u++.check::v))
    (l : A≤4400+10489*(u++.check::v).length) (e : g=size B (u++.check::v)) :
    let t := date A B g X d u
    let z := level d X u
    let i := station A B u v
    Path.Report x i t (sign z) ∧
    Pending (run x t) i (cutoff A B (u++.check::v)-t) (after g X d u v) (sign z) := by
  obtain ⟨p,q⟩ := locate A d h.limit e
  obtain ⟨m,n⟩ := placement l B
  obtain ⟨o,t,w,r,b⟩ := h.pulse
  have a : t+Tally.mark o+time (Tap.value o) (before g X d u)=date A B g X d u := by rw [r,b];rfl
  have y : value (Tap.value o) (before g X d u)=sign (level d X u) := by rw [b,q]
  have k := divide d h.limit e
  have f := h.receiver.waiting w k a p m (soon A d h.limit e)
  rw [y] at f
  exact ⟨h.receiver.report w k a p y n,f⟩

theorem Active.future (h : Active x A B X d (u++.check::v))
    (e : g=size B (u++.check::v)) :
    detector.eventually (run x (date A B g X d u)) ↔ 0<level d X (u++.check::v) := by
  constructor
  · rintro ⟨n,f⟩
    rw [←run_add] at f
    exact h.alarm.mp ⟨_,f⟩
  intro p
  have a := later A d h.limit e p
  refine ⟨alarmAt A B (u++.check::v) (level d X (u++.check::v))-date A B g X d u,?_⟩
  rw [←run_add,Nat.add_sub_of_le a]
  exact (h.positive p).1

theorem Active.compare (h : Active x A B X d (u++.check::v))
    (l : A≤4400+10489*(u++.check::v).length) :
    let g := size B (u++.check::v)
    Contact x (station A B u v) (date A B g X d u) g (level d X u) (level d X (u++.check::v)) := by
  let g := size B (u++.check::v)
  let t := date A B g X d u
  let i := station A B u v
  let z := level d X u
  obtain ⟨r,s⟩ := h.pending (u:=u) (v:=v) l (g:=g) rfl
  have f : put (run x t) i (sign z)=run x t := by
    funext j
    rw [put]
    split
    · subst j
      exact s.raw.symm
    rfl
  have k := activated s h.limit rfl
  have a := k (sign z)
  rw [f] at a
  refine ⟨r,a,fun b => ⟨k b,?_⟩⟩
  by_cases m : b=sign z
  · subst b
    rw [f,and_iff_right rfl]
    exact h.future (u:=u) (v:=v) rfl
  have n : b=(!sign z) := by cases b <;> cases r1 : sign z <;> simp [r1] at *
  have p := s.set (!sign z)
  obtain ⟨q,w⟩ := starts g X d u v
  obtain ⟨y,o⟩ := delayed A d h.limit (g:=g) (u:=u) (v:=v) rfl
  have v1 := soon A d h.limit (g:=g) (u:=u) (v:=v) rfl
  rw [w] at p y o
  refine iff_of_false ?_ (fun e => m e.1)
  rintro ⟨j,c⟩
  rw [n] at c
  exact miss p o (.inr (by unfold z;omega)) j c

end Rule30.LampStop.Octave.Meter.Stream
