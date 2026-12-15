import Rule30.MotorProgramLanes

/-! The finite certificate. Each of the eight checks covers all 256 masks.
The low prefix of the growing register suffices through tick 539. The
rest of the check uses the ordinary light cone of the station. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program
open Plan.Packed

/-- The last loop iteration has index zero in this countdown. -/
def byte (k : Nat) := if k=17 ∨ k=10 then 5 else 53

def rounds (z : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    let mid := moveWord z
    (portion mid 54 8 == solid (byte k) 8) && rounds (moveWord mid) k

/-- No trigger on any of these passes. -/
def quiet (z : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (portion z 0 7 == solid 124 7) && quiet (moveWord z) k

def reset (j : Input) := after (stamp j) 36
def edited (z : Nat) := z ^^^ (ones 256 <<< (256*79))
def frontier (z : Nat) := after z 12
def terminal (z : Nat) := moveWord (frontier z)

/-- At tick 539 the head starts at 68. The first 406 sites of the cone
from −308 through 308 end just before the payload at 98. -/
def left := pack (fun i => seed 68 0 (↑i-308)) 406
def cone (z : Nat) := join 256 406 (solid left 406) z

def samples (z : Nat) : Nat → Nat
  | 0 => z &&& ones 256
  | k+1 => join 256 1 (z >>> (256*(k+1))) (samples (update 256 z) k)

/-- Time 539 in the least significant bit, time 847 in the top bit. -/
def highTrace : Nat := 0x7925c728a596db69a9d62b45acd6c34f0ebc92e39452cb6db4d4eb15a2d66b61a7875e4971ca2
def lowTrace := highTrace + 2^308

def valid (j : Input) : Bool :=
  let z := reset j
  let r := target j
  rounds (stamp j) 18 &&
    (portion (after (stamp j) 35) 85 1 == paint r 1 0 1) &&
    (portion z 77 3 == paint r 4 3 3) &&
    (portion (moveWord z) 54 8 == solid 133 8) &&
    quiet z 12 &&
    (portion (frontier z) 0 7 == paint r 44 102 7) &&
    (portion (terminal z) 0 7 == paint r 83 86 7) &&
    (samples (cone (terminal z)) 308 == paint r highTrace lowTrace 309) &&
    quiet (edited z) 12 &&
    (portion (frontier (edited z)) 0 7 == solid 102 7)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
theorem checked (j : Input) : valid j=true := by
  have all : ∀ a : Fin 8, valid a=true := by decide +kernel
  exact all j

end Rule30.Quick.Seven.Library.Steer.Motor.Loop.Program
