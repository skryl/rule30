import Rule30.CompassQueueFlareRejoinRead
import Rule30.CompassQueueFlareClosed

/-! A generated head at a fixed physical site. The high ray
repeats every 4096 ticks. Its two initial values are exactly
one bit apart, at the original second-input tap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
open Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)
open Fast (Top)
open Center.Reverse (word)
open Ruler (frame)

def zeros (k : Nat) := List.replicate k false
def ticks (k : Nat) := 7058+8192*Queue.body (zeros k)
def pos (k : Nat) : Int := 6-↑(ticks k)
def high (b : Bool) := if b then 0x17b9d83 else 0x17b9583
def near (b : Bool) := if b then 0x18473c5 else 0x1847bb7
def final (b : Bool) := if b then 0x1661885 else 0x1661584

theorem add (x t n : Nat) :
    Ray.walk x (t+n)=Ray.walk (Ray.walk x t) n := by
  induction n with
  | zero => rw [Nat.add_zero];rfl
  | succ n ih => rw [←Nat.add_assoc,Ray.walk,ih];rfl

variable (k : Nat) (b : Bool)

set_option maxRecDepth 22000 in
theorem cycle : Ray.walk (high b) 4096=high b := by
  cases b <;> exact Fast.Film.verify (w:=25) (n:=13) (by decide +kernel)

theorem periods (n : Nat) : Ray.walk (high b) (4096*n)=high b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,add,ih,cycle]

set_option maxRecDepth 22000 in
theorem window : Ray.walk (high b) (ticks k-17)=near b := by
  rw [show ticks k-17=4096*(1+2*Queue.body (zeros k))+2945 by unfold ticks;omega,
    add,periods]
  cases b <;> exact Fast.Film.verify (w:=25) (n:=13) (by decide +kernel)

theorem arrived : Ray.walk (high b) (ticks k)=final b := by
  have z := congrArg (fun y => Ray.walk y 17) (window k b)
  dsimp only at z
  rw [←add,Nat.sub_add_cancel (by unfold ticks;omega)] at z
  rw [z]
  cases b <;> decide +kernel

theorem heads : final b%256=132+b.toNat := by cases b <;> rfl

theorem origin : high b=Ray.walk (high false) (if b then 32 else 0) := by
  cases b <;> decide +kernel

theorem firstBit : Ray.walk (high b >>> 11) 32=(high b >>> 11) ^^^ 1 := by
  cases b <;> decide +kernel

set_option maxRecDepth 22000 in
theorem lastBit : Ray.walk (high b) 2048=high b ^^^ 1 := by
  cases b <;> exact Fast.Film.verify (w:=25) (n:=13) (by decide +kernel)

theorem earlier : ∀ i : Fin 17, (Ray.walk (near b) i.val >>> (17-i.val))%256≠133 := by
  cases b <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Beacon
