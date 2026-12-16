import Rule30.CanalBallotRepairCircuit

/-! A three-input Boolean operation with no header to the east.
The generated occupancy and payload codes have one varying bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction

def signal (a b c : Bool) := a || !(b || c)
def bits (a b c : Bool) := a.toNat+2*b.toNat+4*c.toNat
def input (a b c : Bool) := 0xb43a3761b3+(bits a b c <<< 41)
def line (p : Bool) : Nat := if p then 0x4b51329c else 0x24b51329c
def start (p : Bool) : Nat := if p then 0xde719c else 0x2de719c
def next (p : Bool) : Nat := if p then 0x5329c else 0x1329c

set_option maxRecDepth 5400
set_option maxHeartbeats 10000000
set_option Elab.async false

theorem early (a b c : Bool) :
    Screen.check 34 (· == line (signal a b c)) 14 12 (Repair.band 44 (input a b c))=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem gate (a b c : Bool) :
    Screen.check 26 (· == start (signal a b c)) 33 12 (Repair.band 44 (input a b c))=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem copy (p : Bool) :
    Screen.check 19 (· == next p) 20 45 (Repair.band 26 (start p))=true := by
  cases p <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
