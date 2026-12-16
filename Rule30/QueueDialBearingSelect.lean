import Rule30.QueueDialBearingHead

/-! An absolute phase on each ray. The residue for a ray is independent of the current FIFO contents. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false

def angle (x : Int) (t : Nat) : Int := (38+x+39*↑t)%143

def edge (i : Int) : Int := (118*(54-i))%143

theorem aligned (i : Int) (t : Nat) :
    angle (i+↑t) t=92 ↔ (↑t:Int)%143=edge i := by
  unfold angle edge
  omega

def choose : Nat → Int → Nat
  | 0,z => ((-z)%143).toNat
  | j+1,z => choose j (72*z)

theorem bounded (j : Nat) (z : Int) :
    choose j z<143 ∧ (z+↑(2^j*choose j z:Nat))%143=0 := by
  induction j generalizing z with
  | zero => rw [choose,Nat.pow_zero,Nat.one_mul];omega
  | succ j ih =>
    have e := ih (72*z)
    rw [choose,Nat.pow_succ,Nat.mul_right_comm]
    omega

variable (p : CTS.Program) (w : Word) (n r : Nat)
def pick := r+choose (step p w n) (↑(stamp p w n r)-edge (ray p w n))
def date := stamp p w n (pick p w n r)
def point := site p w n (pick p w n r)

theorem limits : r≤pick p w n r ∧ pick p w n r<r+143 := by
  have z := bounded (step p w n) (↑(stamp p w n r)-edge (ray p w n))
  unfold pick;omega

theorem instant : (↑(date p w n r):Int)%143=edge (ray p w n) := by
  have z := (bounded (step p w n) (↑(stamp p w n r)-edge (ray p w n))).2
  have y : (edge (ray p w n))%143=edge (ray p w n) := Int.emod_emod ..
  rw [date,stamp,pick,Nat.mul_add,←Nat.add_assoc,←stamp]
  omega

theorem atAngle : angle (point p w n r) (date p w n r)=92 :=
  (aligned _ _).mpr (instant p w n r)

theorem reported (l : flow p w n≠[]) :
    run (seed p w) (date p w n r) (point p w n r)=true ↔
      (flow p w n).head?=some true := head p w n l _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
