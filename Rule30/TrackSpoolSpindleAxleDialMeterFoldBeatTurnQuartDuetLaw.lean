import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetStep

/-!
Every eight polls the outer program returns with all of its
registers restored. Its computed Boolean condition toggles a new
register bit. The new bit is available to steer the next cycle.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet
set_option maxHeartbeats 42000000
set_option maxRecDepth 14000

structure Data where
  hi : Bool
  dir : Bool
  lo : Bool
  gate : Bool
  bit : Bool
  acc : Fin 4
deriving Repr, DecidableEq

def Data.carry (x : Data) := x.hi ^^ (x.dir && x.lo)
def Data.enabled (x : Data) := x.gate ^^ (x.dir && !x.lo)
def Data.negative (x : Data) := if x.carry then x.bit else x.lo && (x.dir || x.gate)
def Data.written (x : Data) : Fin 4 :=
  if x.carry && !x.enabled then ⟨(4-x.acc.val)%4,by omega⟩
  else ⟨(x.acc.val+if x.negative then 3 else 1)%4,by omega⟩
def Data.next (x : Data) : Data :=
  {x with bit:=x.bit ^^ x.carry,acc:=x.written}
def Data.word (x : Data) :=
  8*x.gate.toNat+4*x.bit.toNat+2*(x.acc.val%2)+x.acc.val/2
def Data.box (x : Data) : Box :=
  ⟨false,x.dir,⟨(2*x.hi.toNat+x.lo.toNat)%4,by omega⟩,⟨x.word%16,by omega⟩⟩

def march (x : Box) : Nat → Box
  | 0 => x
  | k+1 => (march x k).next
def exec (x : Data) : Nat → Data
  | 0 => x
  | k+1 => (exec x k).next

theorem law (x : Data) : march x.box 8=x.next.box := by
  rcases x with ⟨h,d,l,g,b,r⟩
  revert h d l g b r
  decide +kernel

theorem advance (x : Box) (k r : Nat) : march x (k+r)=march (march x k) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [←Nat.add_assoc,march,ih,march]

theorem sequence (x : Data) (k : Nat) : march x.box (8*k)=(exec x k).box := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,advance,ih,law,exec]

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart.Duet
