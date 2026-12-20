import Rule30.BobbinRelayRailFifteen

/-! A pulse crosses either raw record unchanged and returns all 237 cells. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000

def pulse15 : Trace := [hot,warm,hot,cold,hot,cold,hot,warm,hot,warm,hot,warm,hot,warm,cold]
def marker : Trace := [cold,hot,warm,hot,hot]

def word : Bool → Nat
  | false => 0x3bf8586bb426a65133e501eba9bc1854971a81bfa633bf1feb87cbddbee
  | true => 0x3bf8586bb426bfa5961901eb6cf24d845c7fca769601de27abb3cbddbee

def record (b : Bool) : Tape := (word b).testBit

theorem table (b : Bool) : walk pulse15 (record b) 237=pulse15 ∧
    ∀ i : Fin 237,fillTrace pulse15 (record b) i.val=record b i.val := by
  cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
