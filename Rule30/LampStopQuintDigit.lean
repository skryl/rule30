import Rule30.GridRevisitClockRailCounterRestartScript

/-!
Ten end markers travel after a train of whole 15-tick pulses.
The marker labels are a digit in 0 through 4 and a bit.
A twelve-ray section moves to the previous digit. At digit zero
it borrows one full pulse and inverts the bit.
-/
namespace Rule30.LampStop.Quint.Digit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000

abbrev D := Fin 5
def lead : D → Bool → Trace
  | 0,b => if b then digits "22201220" else digits "21200212212"
  | 1,b => if b then digits "02021201212" else digits "0202020202020"
  | 2,b => if b then digits "000202020" else digits "000212220212"
  | 3,b => if b then digits "020012122012" else digits "0200122021212"
  | 4,b => if b then digits "1212120002122" else digits "121212121212"

def phase : D → Nat
  | 0 => 3
  | 1 => 4
  | 2 => 8
  | 3 => 10
  | 4 => 13

def gain : D → Nat
  | 0 => 7
  | 1 => 11
  | 2 => 8
  | 3 => 10
  | 4 => 9

def prev (r : D) : D := ⟨(r.val+4)%5,by omega⟩
def beat (r : D) (b : Bool) := b ^^ (r==0)
def word : Nat := 0x1df
def later := digits "212020212121210"
def path (r : D) (b : Bool) : Path := ⟨10,gain r,later,lead (prev r) (beat r b)⟩
def delay (i : Nat) (r : D) := 15*i+phase r
def Ready (x : Tape) (n i : Nat) (r : D) (b : Bool) :=
  Primed x n pulse (delay i r) (lead r b)

theorem table (r : D) (b : Bool) :
    (path r b).good word (phase r) pulse (lead r b)=true := by
  revert r b
  decide +kernel

end Rule30.LampStop.Quint.Digit
