import Rule30.MarchToggleReturn

namespace Rule30.MovingReel.March.Toggle
open Drive (Command)
open Cache (keep)
open Echo (Segment Has Runs West route field Agree)
open Duo (live)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 10000
set_option maxHeartbeats 5600000
set_option Elab.async false

variable {p q z : Row} {a b c d : Bool} {n i : Nat}

/-! One full Duo memory cycle, a swap and a physical header
selecting the action on the returned operand. -/
open Duo (Instruction stored)
open Fifo (lane)
def time (u : Instruction) := 748+52*u.delay
def distance (u : Instruction) := 343+26*u.delay
def install (u : Instruction) (p : Row) := Duo.install u (stageIn p)
def next (z : Row) (u : Instruction) := view (run z (time u)) (-(distance u:Int))

variable {u : Instruction}

theorem contracts (h : Agree p q i) (u : Instruction) :
    Agree (install u p) (install u q) (i+1) := Duo.contracts (more h) u

theorem waiting (w : Echo.West z (install u p)) (h : Has z (live a b))
    (l : i≤u.delay) : Has (station z (12+2*i)) (stored b (u.op a b)) :=
  Duo.waiting w h l

theorem before (w : Echo.West z (install u p)) (h : Has z (live a b)) :
    Echo.West (Duo.next z u) (stageIn p) ∧ Has (Duo.next z u) (live b (u.op a b)) :=
  Duo.round w h

theorem finish (z : Row) (u : Instruction) :
    station (operating (Duo.next z u)) 5=next z u := by
  funext j
  simp only [station,operating,strip,sense,Duo.next,next,view_run,←run_add,view]
  rw [show Duo.time u+(26*8+(2+26*5))=time u by unfold time Duo.time;omega]
  congr 1
  unfold position distance Duo.distance
  omega

theorem round (w : Echo.West z (install u p)) (h : Has z (live a b)) :
    Echo.West (next z u) p ∧ Has (next z u) (live (!(u.op a b)) (b ^^ u.op a b)) := by
  have g := before w h
  rw [←finish]
  exact (recover g.1 g.2).2

theorem generated (w : Echo.West z (install u p)) (h : Has z (live a b)) :
    operating (Duo.next z u) (-1)=u.op a b := by
  have g := before w h
  exact (recover g.1 g.2).1

theorem diagnostic (w : Echo.West z (install u p)) (h : Has z (live a b)) (d : Bool) :
    let y := station (Switch.set (operating (Duo.next z u)) d) 5
    Echo.West y p ∧ Has y (live (!(u.op a b)) (b ^^ d)) := by
  have g := before w h
  have r := handover g.1 g.2
  exact replace r.1 r.2 d

end Rule30.MovingReel.March.Toggle
