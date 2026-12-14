import Rule30.TwiceLaunch

/-!
Finite checks for arbitrary continuations of a packet.
Two schedules near tick 201 retain extra cells using single steps.
-/
namespace Rule30.Twice

def early (u c : Bool) := (!u) && c
def late (u c : Bool) := u && c

namespace Cert
open Packet Plan.Packed Stride
open Forward.Cert (edit)

def block (b c : Bool) := join 1 404 (code b) (state c)
def wide (a b c : Bool) := join 1 404 (code a) (block b c)

def relative (u : Bool) (t : Nat) := t-delay u

def route (u c : Bool) (t : Nat) :=
  if u || decide (t<215) then
    List.replicate (relative u t / 3) true ++ List.replicate (relative u t % 3) false
  else if t=215 then
    if c then parse "133333333333313331333333313333333333333333333333333333313311333333333133"
    else parse "313133333333313333333133133133333333333333333333333133333333333333333313"
  else
    if c then parse "13333333333331333133333331333333333333333333333333333331331333333333333"
    else parse "31313333333331333333313313313333333333333333333333333333333333333333333"

def shot (u b c : Bool) (t : Nat) := evolve (block b c) (relative u t)

def pass (u b c : Bool) (t : Nat) :=
  decide (delay u+elapsed (route u c t)=t) &&
    checkSteps (shot u b c t) 130 408 (block b c) (route u c t)

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem old (u b c : Bool) :
    pass u b c 196=true ∧ (shot u b c 196).testBit 119=b := by
  decide +revert +kernel

theorem controls (u b c : Bool) :
    pass u b c 203=true ∧ (shot u b c 203).testBit 121=early u c ∧
      (shot u b c 203).testBit 129=late u c ∧
      (shot u b c 203).testBit 119=(!(b ^^ early u c)) := by
  decide +revert +kernel

theorem first (u b c : Bool) :
    pass u b c 204=true ∧ (shot u b c 204).testBit 119=(b ^^ early u c) := by
  decide +revert +kernel

theorem before (u b c : Bool) :
    pass u b c 215=true ∧ (shot u b c 215).testBit 119=(!(b ^^ c)) := by
  decide +revert +kernel

theorem second (u b c : Bool) :
    pass u b c 216=true ∧ (shot u b c 216).testBit 119=(b ^^ c) := by
  decide +revert +kernel

def snap (a b c : Bool) := evolve (wide a b c) 177

theorem delayed (a b c : Bool) :
    checkSteps (snap a b c) 524 812 (wide a b c) (List.replicate 59 true)=true := by
  decide +revert +kernel

theorem replace (a b c v : Bool) :
    agree 524 (edit (snap a b c) 523 v) (snap a v c)=true := by
  decide +revert +kernel

end Cert
end Rule30.Twice
