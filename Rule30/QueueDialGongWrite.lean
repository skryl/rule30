import Rule30.QueueDialGongPop

/-! Each append uses one first self-return for zero and two for one. The preceding symbols need never be parsed by this procedure. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed

local notation "unitClock" => Portico.unit

def write (q : Clock) (j : Nat) (x : Row) (b : Bool) (t : Nat) :=
  if b then ∃u v,first q (j+2) x x u ∧
      first q (j+1) (frame x u) (frame x u) v ∧ t=u+v
  else first q (j+2) x x t

def push (q : Clock) (j : Nat) (x : Row) : Word → Nat → Prop
  | [],t => t=0
  | b::v,t => ∃u d,write q j x b u ∧ push q (j+3) (frame x u) v d ∧ t=u+d

variable (q : Clock) (z : q.P=1)
include z

theorem written (j a : Nat) (b : Bool) (t : Nat) :
    write q j (q.row a) b t ↔ t=2^j*(4+2*b.toNat) := by
  cases b
  · rw [write,if_neg (by decide),self q z,Nat.pow_add];rfl
  rw [write,if_pos rfl]
  constructor
  · rintro ⟨u,v,h,g,rfl⟩
    rw [relative q z] at g
    rw [(self q z ..).mp h,(self q z ..).mp g,Nat.pow_add,Nat.pow_succ]
    simp;omega
  intro h
  refine ⟨_,2^(j+1),(self q z ..).mpr rfl,?_,?_⟩
  · rw [relative q z];exact (self q z ..).mpr rfl
  rw [h,Nat.pow_add,Nat.pow_succ]
  simp;omega

theorem pushed (j a : Nat) (v : Word) (t : Nat) :
    push q j (q.row a) v t ↔ t=2^j*body v := by
  induction v generalizing j a t with
  | nil => simp [push,body]
  | cons b v ih =>
    rw [push]
    constructor
    · rintro ⟨u,d,y,f,rfl⟩
      rw [relative q z] at f
      rw [(written q z ..).mp y,(ih ..).mp f,body,Nat.pow_add,show 2^3=8 from rfl,
        Nat.mul_assoc,←Nat.mul_add]
    intro h
    refine ⟨_,2^(j+3)*body v,(written q z ..).mpr rfl,?_,?_⟩
    · rw [relative q z];exact (ih ..).mpr rfl
    rw [h,body,Nat.pow_add,show 2^3=8 from rfl,Nat.mul_assoc,←Nat.mul_add]

theorem extended (j : Nat) (w v : Word) (t : Nat) :
    push q (j+3*w.length) (q.row (release j w)) v t ↔
      release j w+t=release j (w++v) := by
  rw [pushed q z,release,release,Queue.append,Nat.add_right_comm (body w),
    Nat.mul_add (2^j) (body w+2),Nat.pow_add,←Nat.mul_assoc]
  exact (Nat.add_left_cancel_iff ..).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Gong
