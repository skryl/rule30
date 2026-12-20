import Rule30.GridRevisitClockRailParityCrossSelect
import Rule30.BobbinRelayRailTwinStageRaceOpposedSource

/-!
A common physical interface for non-destructive signed unit instructions
and a live conditional reload. Only subtraction has a precondition.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
open Opposed (Joint)

namespace Dispatch

inductive Instr where
  | unit (o : Op)
  | reload (extra base : Nat)
  deriving DecidableEq

def Instr.width : Instr → Nat
  | .unit _ => 4275
  | .reload k m => Signal.span k m

def Instr.cost : Instr → Nat
  | .unit _ => 517
  | .reload k m => Select.cost k m

def Instr.sense : Instr → Nat
  | .unit _ => 89
  | .reload .. => 1

def Instr.ray : Instr → Nat
  | .unit _ => 771
  | .reload .. => 0

def Instr.slot : Instr → Tape → Tape
  | .unit o => o.slot
  | .reload k m => Select.block k m

def Instr.valid : Instr → Nat → Prop
  | .unit o => o.safe
  | .reload .. => fun _ => True

def Instr.act : Instr → Nat → Nat
  | .unit o => o.act
  | .reload k m => fun j => if j=0 then m+k else m

def Instr.top : Instr → Nat → Nat
  | .unit _ => fun i => i+229
  | .reload k m => fun _ => Select.head k m-1

theorem Instr.bounds (o : Instr) :
    0<o.sense ∧ o.sense≤o.cost ∧ o.cost<o.width ∧ o.ray<o.width := by
  cases o with
  | unit => simp [sense,cost,width,ray]
  | reload k m =>
    have := Select.bounds k m
    simp only [sense,cost,ray,width]
    omega

variable {x y s : Tape} {n i j : Nat} {o : Instr}

theorem Instr.step (hn : 2≤n) (h : Joint x n (i+1) j false)
    (d : drop x n=o.slot s) (a : o.valid j) :
    Joint (passes x o.cost) (n+o.width) (o.top i+1) (o.act j) false ∧
    drop (passes x o.cost) (n+o.width)=s := by
  cases o with
  | unit o => exact command hn h d a
  | reload k m =>
    rw [Instr.top,show Select.head k m-1+1=Select.head k m by unfold Select.head Select.trim;omega]
    exact Select.active h d

theorem Instr.raw (hn : 2≤n) (h : Joint x n (i+1) j false) (d : drop x n=o.slot s) :
    passes x o.sense (n+o.ray)=(j != 0) := by
  cases o with
  | unit o => exact (read (o:=o) hn h d).1
  | reload k m => exact Select.generation h d

def cut (j : Nat) := Opposed.cut j 0
def head (j : Nat) := 154*j+66
def source (j : Nat) (s : Tape) :=
  Rec.concat (passes (Opposed.east false true j) (15*(22*j+10))) (cut j) s

theorem large (j : Nat) : 2≤cut j := Opposed.large _ _

theorem installed (j : Nat) (s : Tape) :
    Joint (source j s) (cut j) (head j+1) j false ∧ drop (source j s) (cut j)=s := by
  have a : Turn.front false j 0+(22*j+10)=head j+1 := by unfold Turn.front head;omega
  have b : Turn.back true j 0=22*j+10+j := by simp [Turn.back,Stage.rate];omega
  have h := Opposed.move (Turn.always false true j 0) (r:=22*j+10) (by rw [b];omega)
  rw [a,b,Nat.add_sub_cancel_left] at h
  exact ⟨Opposed.transport (large j) (fun _ hu => (if_pos hu).symm) h,Rec.tail _ _ _⟩

end Dispatch

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Register
