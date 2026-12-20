import Rule30.BobbinRelayRailFifteenFive
import Rule30.BobbinRelayRailFifteenCount

/-!
A one-trit input followed by a period-15 counter at a rotated phase.
One scan generates two distinct nineteen-ray words from the same
nineteen input rays. Either word survives every complete pulse.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def pulse : Trace := [cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold,hot,warm,hot]
def mark : Trace := [hot,hot,hot,warm,hot,cold,hot,cold,hot]
def line : Nat → Trace
  | 0 => mark
  | i+1 => pulse ++ line i

def control (b : Bool) := if b then hot else cold
def incoming (b : Bool) (i : Nat) := control b :: line i

def start : Tape := (0x69620 : Nat).testBit
def plate (b : Bool) : Tape := (if b then 0x171df else 0x171e0 : Nat).testBit

theorem head (b : Bool) :
    carry (control b) start 19=cold ∧
    ∀ j : Fin 19,send (control b) start j.val=plate b j.val := by
  decide +revert +kernel

variable {x : Tape} {n i : Nat} {b : Bool}

theorem first (h : At x n (incoming b i)) :
    state x n=control b ∧ At (passes x 1) n (line i) := by
  exact List.cons.inj h

theorem wire (h : At x (n+1) (incoming b i)) : passes x 1 n=b := by
  change (state x (n+1)).bit=b
  rw [(first h).1];cases b <;> rfl

theorem emit (h : At x n (incoming b i)) (w : Window x n 19 start) :
    Window (passes x 1) n 19 (plate b) ∧ state x (n+19)=cold := by
  have a := w.send
  rw [(first h).1] at a
  refine ⟨fun j l => (a j l).trans ((head b).2 ⟨j,l⟩),?_⟩
  rw [along,(first h).1,sameCarry (x:=drop x n) (y:=start) (l:=19) w,(head b).1]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick
