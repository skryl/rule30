import Rule30.QueueDialBearingLiteral

/-! Calibrate polarity from the starting field and retry on every full three-bit stride. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false

def pin (q : Clock) (n : Nat) := q.tap (3*n+1)
def bias (q : Clock) (n : Nat) := q.x (pin q n)
def wait (q : Clock) (n : Nat) :=
  skip (3*n) false + 2^(3*n+1)*(bias q n).toNat

theorem phase (q : Clock) (n : Nat) (b : Bool) (v : Word) (k : Nat) :
    launch (3*n) (b::v)+wait q n+2^(3*n+3)*k =
      2^(3*n+1)*(4*(body v+1)+b.toNat+(bias q n).toNat+4*k) := by
  have f : launch (3*n) (b::v)+skip (3*n) false=
      launch (3*n+3) v+2^(3*n+1)*b.toNat := by
    rw [←pop (3*n) b v]
    cases b <;> simp [skip] <;> omega
  rw [wait,←Nat.add_assoc,f,formula,show 3*n+3=3*n+1+2 by omega,Nat.pow_add _ _ 2,
    show 2^2=4 from rfl,Nat.mul_assoc,Nat.mul_assoc]
  simp only [Nat.mul_add,Nat.mul_assoc]

theorem raw (q : Clock) (n : Nat) (b : Bool) (v : Word) (k : Nat) :
    q.row (launch (3*n) (b::v)+wait q n+2^(3*n+3)*k) (pin q n)=b := by
  rw [phase,←Nat.zero_add (2^(3*n+1)*_),pin,q.stride,q.zero,←pin,←bias]
  cases b <;> cases bias q n <;> simp <;>
    first | omega | apply Bool.eq_false_iff.mpr;omega

variable (p : CTS.Program) (w : Word) (n : Nat)
def start := openAt p w n+wait (clock p w) n
def ray := pin (clock p w) n
def step := level p w + (3*n+3)
def hour := (clock p w).P*start p w n+1
def stamp (k : Nat) := hour p w n+2^step p w n*k
def site (k : Nat) := ray p w n+↑(stamp p w n k)

theorem physical (k : Nat) :
    frame (seed p w) (stamp p w n k)=
      (clock p w).row (start p w n+2^(3*n+3)*k) := by
  rw [stamp,hour,step,Nat.pow_add,←power,Clock.row,Nat.mul_add,←Nat.mul_assoc]
  change frame _ (_+1+_) = frame (frame _ 1) _
  rw [←Ruler.add,Nat.add_comm _ 1,Nat.add_assoc];rfl

theorem head (l : flow p w n≠[]) (k : Nat) :
    run (seed p w) (stamp p w n k) (site p w n k)=true ↔
      (flow p w n).head?=some true := by
  change frame _ _ (ray p w n)=true ↔ _
  rw [physical,start,openAt,ray]
  cases y : flow p w n with
  | nil => exact False.elim (l y)
  | cons b v => rw [raw];simp

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Bearing
