import Rule30.BobbinLogicTailBoundaryPulseProgram
import Rule30.GridRevisitAlarm

/-! Place a fixed, continuously observed alarm after an arbitrarily late
register. Its preparation depends on the date and desired polarity alone.
There is no early or late false positive, and the initial exteriors are
always alternating on the west and zero on the east. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace Field.Pair.BoundaryPulse.Sentry
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open HiddenTile
open Register (detector)
open Restart (Past)

variable {x : Tape} {T n : Nat} {b p : Bool}

def size (t : Nat) := (11*(t+78+69)+49)/10
def port (t : Nat) := Turn.origin (size t) 1
def date (t : Nat) := Turn.report (size t) (t+78)
def target (p : Bool) (t : Nat) := Turn.chain (size t) [⟨true,p⟩]
def continuation (p : Bool) (t : Nat) : Tape :=
  fun i => target p t (port t-1-↑i)
def shift (t n : Nat) := (t:Int)-↑n-port t
def put (x : Tape) (t n : Nat) := Fir.view (RingScan.row x) (shift t n)
def bound (t : Nat) := Restart.base (Turn.extent (size t) 78)-4*↑t

theorem output (h : steps x T n=b) :
    Rule30.run (put x T n) T (port T)=b := by
  rw [←run_eq,atTime,Cascade.frame] at h
  rw [put,Fir.view_run,Fir.view,shift,Int.sub_add_cancel]
  simpa using h

theorem exactWest (d : drop (steps x T) (n+1)=continuation p T) :
    ∀i,i<port T → Rule30.run (put x T n) T i=target p T i := by
  intro i l
  have g := congrFun d (port T-1-i).toNat
  rw [drop,←run_eq,atTime,Cascade.frame,continuation,
    show port T-1-↑(port T-1-i).toNat=i by omega] at g
  rw [put,Fir.view_run,Fir.view,shift,
    show ↑T-↑n-port T+i=(0:Int)+↑T-↑(n+1+(port T-1-i).toNat:Nat) by omega]
  exact g

theorem exterior (d : drop (steps x T) (n+1)=continuation p T) :
    Past (put x T n) (bound T) ∧ ∀i,i> -shift T n → put x T n i=false := by
  constructor
  · apply Grid.Revisit.Threshold.Finite.earlier (t:=T)
    intro i hi
    rw [exactWest d _ (by unfold Restart.base Turn.extent at hi
                          unfold port Turn.origin Turn.port Buffer.center
                          omega)]
    exact Turn.west (size T) [⟨true,p⟩] _ hi
  intro i l
  rw [put,Fir.view,RingScan.row,if_pos (by omega)]

theorem fires (h : steps x T n=b) (d : drop (steps x T) (n+1)=continuation p T)
    (t : Nat) : detector.fires (Rule30.run (put x T n) t) ↔ t=date T ∧ (b ^^ p)=true := by
  have a : Turn.State (Rule30.run (put x T n) T) (size T) b [⟨true,p⟩] :=
    ⟨output h,exactWest d⟩
  have v := a.next
  rw [Turn.State,Turn.chain,List.length_nil,Turn.origin,Int.natCast_zero,
    Int.mul_zero,Int.add_zero,Turn.Command.action,Bool.and_true] at v
  apply Turn.alarm _ (by unfold size;omega)
  rw [run_add _ (T+78) 69,run_add _ T 78,←v.1]
  exact Turn.docked v.2

def load (p : Bool) (t : Nat) := Arm.stock (continuation p (t+42))
def board (x : Tape) (t n : Nat) := put x (t+42) (n+60)

theorem report (hn : 2≤n) (h : Mark (steps x T) n (register b))
    (d : drop (steps x T) n=load p T) :
    Rule30.run (board x T n) (T+42) (port (T+42))=b ∧
    Past (board x T n) (bound (T+42)) ∧
    (∀i,i> -shift (T+42) (n+60) → board x T n i=false) ∧
    ∀t,detector.fires (Rule30.run (board x T n) t) ↔
      t=date (T+42) ∧ (b ^^ p)=true := by
  obtain ⟨_,q,e⟩ := Arm.drive hn h d
  rw [←steps_add] at q e
  exact ⟨output q,(exterior e).1,(exterior e).2,fires q e⟩

end Field.Pair.BoundaryPulse.Sentry

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
