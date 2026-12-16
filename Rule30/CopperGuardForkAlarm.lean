import Rule30.CopperGuardForkMoving

/-!
The station is placed using one common post-contact allowance
in strobes. It has no timer. Its first spatial 01 is prescribed
on zero and prohibited forever on one.
-/
namespace Rule30.Copper.GuardFork.Socket
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Tower.Sentry.Canal.Repetition (Failed)
open CopperGuard.Two (hitAt)
open Watched (alarm)

variable (q : Socket)

def allowance := q.period*q.budget
def links := max (q.tick+1) ((q.allowance+56)/129)
def due := q.tick+(72+129*q.links)
def station := q.port-41*↑q.links
def origin : Int := 31+41*↑q.links
def start (v : Word) := Copper.place (q.seed v) q.station

theorem reserved : q.tick<q.links := by unfold links;omega

theorem timely : q.tick+q.allowance≤q.due := by unfold due links;omega

theorem close (h : 129*(q.tick+1)+72≤q.allowance) :
    q.due<q.tick+q.allowance+129 := by unfold due links;omega

theorem place : q.station+q.origin=q.port+31 := by unfold station origin;omega

variable {v : Word} {b : Bool}

theorem capture (e : q.Meets v b) : run (q.start v) q.tick q.origin=b := by
  rw [start,Copper.translate,q.place,q.contact e]

theorem firstReport (e : q.Meets v false) :
    Watched.Control.First (q.start v) q.due := by
  have p := q.panel v
  have g := (Copper.announce p (Copper.clean p.1 q.reserved) (q.contact e)).1
  exact ⟨(hitAt ..).mpr g.1,fun i h a => g.2 i h ((hitAt ..).mp a)⟩

theorem never (e : q.Meets v true) (i : Nat) : ¬alarm.fires (run (q.start v) i) := by
  have p := q.panel v
  intro h
  have g := (hitAt _ _ _).mp h
  by_cases l : i<q.tick
  · obtain ⟨_,_,_,a⟩ := Copper.clean p.1 q.reserved
    exact a i l g
  rw [show i=q.tick+(i-q.tick) by omega,run_add] at g
  exact (p.block (q.contact e)).1 _ _ g

theorem broken (e : q.Meets v b) : Failed (run (q.start v)) 0 ↔ b=false := by
  have p := q.panel v
  rw [start,Copper.centered,station,Copper.inTime p (Copper.clean p.1 q.reserved),q.contact e]

theorem clocked (e : q.Meets v b) : alarm.eventually (q.start v) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨_,(q.firstReport e).1⟩ rfl
  exact iff_of_false (fun ⟨i,h⟩ => q.never e i h) (by decide)

end Rule30.Copper.GuardFork.Socket
