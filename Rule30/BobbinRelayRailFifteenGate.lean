import Rule30.BobbinRelayRailFifteenFive
import Rule30.BobbinRelayRailFifteenCount

/-! Two disjoint raw fields accumulate the disjunction of two inputs. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000

namespace Accumulate

def code (s : String) : Trace := s.toList.map fun c =>
  if c='0' then cold else if c='1' then warm else hot

def first (a : Bool) : Nat :=
  if a then 0x149877f0b0d7684d7f4b1469afe98cefc7fadb3cbddbee
  else 0x14987422412628d35fd2c51a6fe96586407abb3cbddbee

def second (b : Bool) : Nat :=
  if b then 0xefe161aed09a9944cf9407ab87ca4f5767926c22e3c18517911a6bfa5961901eadb3ca03d753783
  else 0xefe161aed09afe9601de27abb3c9361171e0c28bc88d35fd2c51a6fe96234dfd2cb0c80f56e20b0

def bits (a b : Bool) := first a ||| (second b <<< 185)
def panel (a b : Bool) : Tape := (bits a b).testBit

theorem separate (a b : Bool) :
    (∀i : Fin 185,panel a b i.val=(first a).testBit i.val) ∧
    (∀i : Fin 319,panel a b (185+i.val)=(second b).testBit i.val) := by
  cases a <;> cases b <;> decide +kernel

theorem restore (a b : Bool) : walk pulse15 (panel a b) 504=pulse15 ∧
    ∀ i : Fin 504,fillTrace pulse15 (panel a b) i.val=panel a b i.val := by
  cases a <;> cases b <;> decide +kernel

end Accumulate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
