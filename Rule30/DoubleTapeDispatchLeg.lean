import Rule30.DoubleTapeDispatchClock
import Rule30.TwoFiveGuardedDelay
import Rule30.TwoFiveRearm

/-! A westward delay followed by two guarded geometric countdowns
returns the command to the next register's starting site. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Ring
open Ruler Loop
open Routing.Op (LeftEq Pins)
open Two.Feedback.Five
set_option Elab.async false

def east := (Rearm.loop 0 0).tile
def moveBy (k : Nat) (y : Row) :=
  Guarded.compile (Guarded.delay k) (east.make (east.make y))
def resumeAt (x : Row) (k : Nat) := Guarded.after x (k+11946) (2*k+10840)

variable {x y : Row} {c q : Bool} {k n : Nat}

theorem east.act (q : Bool) : east.act q=(!q) := by cases q <;> decide

theorem moveBy.pins (k : Nat) (h : Pins x n y) :
    Pins (moveBy k x) ((2*k+10840)+n) (moveBy k y) := by
  have a := Guarded.compile.preserve (Guarded.delay k) (east.preserve (east.preserve h))
  rw [Guarded.delay.cells,show east.cells=5420 by rfl,
    show 2*k+(5420+(5420+n))=2*k+10840+n by omega] at a
  exact a

theorem moveBy.send (a : LeftEq x (moveBy k y)) (g : x 1=true) :
    Reached (resumeAt x k) y (x 0) := by
  obtain ⟨_,l,b,u⟩ := Guarded.go (Guarded.delay k) a g
  rw [Guarded.delay.ticks,Guarded.delay.cells] at l b u
  rw [Guarded.delay.compute] at b
  obtain ⟨_,r,v,w⟩ := east.send l u
  obtain ⟨_,z,f,t⟩ := east.send r w
  rw [east.act,v,east.act,b,Bool.not_not] at f
  have next : Reached (Guarded.after (Guarded.after (Guarded.after x k (2*k)) 5973 5420)
      5973 5420) y (x 0) := ⟨z,f,t⟩
  rw [Guarded.after_after,Guarded.after_after,
    show k+5973+5973=k+11946 by omega,show 2*k+5420+5420=2*k+10840 by omega] at next
  exact next

def wait (c : Bool) := if c then 60 else 80
def duration (c : Bool) := 1176+Loop.ticks c+(wait c+11946)
def distance (c : Bool) := 2352+Loop.width c+(2*wait c+10840)
def leg (c : Bool) (y : Row) := body c (moveBy (wait c) y)
def arrival (x : Row) (c : Bool) := Guarded.after x (duration c) (distance c)
def alternate (x : Row) (c : Bool) := resumeAt (modified x c) (wait c)

theorem arrival.eq (x : Row) (c : Bool) : arrival x c=resumeAt (before x c) (wait c) := by
  rw [arrival,duration,distance,resumeAt,before,formed.time,Guarded.after_after,Guarded.after_after]
  rw [Nat.add_assoc 1176,Nat.add_assoc 2352]

theorem leg.pins (c : Bool) (p : Pins x k y) :
    Pins (leg c x) (distance c+k) (leg c y) := by
  rw [distance,Nat.add_assoc]
  exact body.pins _ (moveBy.pins _ p)

theorem leg.send (a : LeftEq x (leg c y)) (g : x 1=true) :
    Gate x c ∧ Reached (arrival x c) y (x 0 ^^ c) ∧
    Reached (alternate x c) y (!(x 0 ^^ c)) := by
  obtain ⟨h,v,z⟩ := body.send a g
  have o := moveBy.send v.1 v.2.2
  have p := moveBy.send z.1 z.2.2
  rw [v.2.1,←arrival.eq] at o
  rw [z.2.1] at p
  exact ⟨h,o,p⟩

def tile (c : Bool) : Guarded.Tile where
  ticks := duration c
  cells := distance c
  pos := by unfold distance;omega
  act q := q ^^ c
  make := leg c
  Observed x := Gate x c
  preserve := leg.pins c
  send := by
    intro x y a g
    have h := leg.send a g
    exact ⟨h.1,h.2.1⟩

theorem times : duration false=13340 ∧ duration true=13327 ∧
    distance false=13353 ∧ distance true=13314 := by decide

theorem location (c : Bool) : center c+duration c-distance c=center (!c) := by
  cases c <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Ring
