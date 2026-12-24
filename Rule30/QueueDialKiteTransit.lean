import Rule30.QueueDialKiteColor

/-! A scout departs site zero on the startup trigger. Every fourth
ordinary tick it sends the current comparison result back east. The
receiver gets one message every six ticks. Blank results travel too. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
open Pulse (Word)
open Ruler (frame)
local notation "line" => Beacon.code.row
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

def scout (k : Nat) := k/2

theorem drift (k : Nat) : scout (k+1)=scout k+(if k%2=1 then 1 else 0) := by
  unfold scout;split <;> omega

def lane (x : Row) (u z : Nat) := wire x ((u-z)/2) (2*(u+1))

def packet (x : Row) (d t : Nat) := lane x (d+4*t) (scout (4*t))

def delivered (x : Row) (d u : Nat) (y : Option Nat) :=
  ∃t,u=d+4*t+scout (4*t) ∧ packet x d t=y

theorem receipt (x : Row) (d t : Nat) (y : Option Nat) :
    delivered x d (d+6*t) y ↔ packet x d t=y := by
  constructor
  · rintro ⟨r,g,h⟩
    unfold scout at g;rw [show t=r by omega];exact h
  exact fun e => ⟨t,by unfold scout;omega,e⟩

theorem geometry (x : Row) (d t : Nat) (g : d=2*(d/2)) :
    let s := (d+4*t-scout (4*t))/2
    bit x s (2*(d+4*t))=run x (d+4*t) (-↑(scout (4*t))) ∧
    bit x s (2*(d+4*t)+1)=run x (d+4*t) (-↑(scout (4*t))-1) := by
  intro s
  unfold bit
  unfold s scout
  constructor <;> congr 1 <;> omega

variable (w : Word)

theorem adjusted (t : Nat) : age w (half w+t)=body w+t := by
  have := Beacon.fits w
  have := even w
  unfold age;omega

theorem contact (t i d : Nat) (g : body w+t=2^i*(2*d+1))
    (a : ∀j<i,2^j≤half w+t) (h : 2^i≤3*t) :
    packet (line w) (Beacon.delay w) t=some (i%3) := by
  have f := even w
  rw [packet,lane,show (Beacon.delay w+4*t-scout (4*t))/2=half w+t by unfold scout;omega]
  apply received w _ i d _ ((adjusted w t).trans g) a
  have := upper i
  unfold lead;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
