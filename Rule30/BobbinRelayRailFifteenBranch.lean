import Rule30.BobbinRelayRailFifteenCount

/-!
A destructive positivity test that returns an ordinary period-15
counter. The first four output trits are independent of the input.
After those four scans, zero has a marker and every positive count
has exactly one pulse before its marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000

def plate := 0x2fe98cefc7fadb3cbddbee1d836067
def lead : Trace := [warm,hot,warm,cold]

def emptyPath : Plan := [
  (16,[cold,hot,warm,hot,hot,warm]),
  (9,[cold,cold,hot,hot,warm,hot,warm,hot]),
  (7,[cold,hot,hot,warm,hot,warm,hot,hot]),
  (3,[warm,hot,warm,hot,warm,hot,warm,hot]),
  (27,[warm,hot,hot,hot,hot,warm,hot,cold,hot]),
  (7,[warm,hot,cold,cold,hot,warm,hot,cold,cold]),
  (7,[warm,cold,cold,hot,hot,warm,hot,warm,hot]),
  (3,[warm,hot,warm,hot,warm,hot,warm,hot,warm]),
  (27,[cold,hot,warm,hot,hot,hot,hot,warm,hot]),
  (3,[hot,cold,cold,hot,hot,warm,cold,hot,hot]),
  (9,[warm,hot,warm,cold,cold,hot,warm,hot,hot])]

def fullPath : Plan := [
  (16,[hot,warm,hot,cold,cold,hot,cold,hot,hot,warm,hot,warm,hot,warm,hot,warm,hot]),
  (9,[warm,hot,warm,hot,warm,cold,hot,warm,hot,cold,cold,hot,warm,hot,hot,warm,hot,cold]),
  (7,[hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,cold,hot,hot,hot,warm,hot,warm,hot]),
  (3,[cold,cold,hot,cold,hot,warm,hot,hot,warm,hot,cold,hot,hot,warm,cold,hot,hot,warm,cold]),
  (27,[warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,hot,hot,hot,warm]),
  (7,[warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,cold,cold,hot,warm,hot]),
  (7,[warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,cold,hot,hot,warm,hot]),
  (3,[warm,hot,cold,cold,hot,cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,warm,hot,warm,hot,warm,hot]),
  (27,[cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot,hot,hot,hot,warm,hot]),
  (3,[hot,cold,cold,hot,cold,hot,warm,hot,hot,warm,hot,cold,cold,hot,warm,hot,cold,cold,hot,hot,warm,cold,hot,hot]),
  (9,[warm,hot,warm,cold,hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,cold,hot,warm,hot,hot])]

theorem empty_ok : verify (lead++marker) emptyPath plate marker=true := by
  decide +kernel

theorem full_ok : verify (lead++(pulse15++marker)) fullPath plate pulse15=true := by
  decide +kernel

def normalize (k : Nat) := (k != 0).toNat

theorem test {x : Tape} {n k : Nat} (h : Has x n k)
    (w : Window x n 118 plate.testBit) :
    At x (n+118) (lead++train (normalize k)) := by
  cases k with
  | zero => exact proven (s:=emptyPath) (w:=plate) h w empty_ok
  | succ k =>
    have a : normalize (k+1)=1 := by simp [normalize]
    rw [a]
    exact proven (s:=fullPath) (w:=plate) h.cons.1 w full_ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch
