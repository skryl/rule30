import Rule30.CopperGuardHarborPortCheck
import Rule30.CopperGuardHarborTwinResult
/-! Internal contacts in the matched autonomous starts and in
both separate diagnostic continuations. A marker here precedes
both kinds of terminal behavior at the final sensor. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Port
variable {y : Row} {v k i : Nat}


set_option maxRecDepth 60000
set_option maxHeartbeats 90000000

private theorem initial :
    Certificate (Twin.seed false) 819 33 ∧ Certificate (Twin.seed true) 814 33 := by
  decide +kernel

theorem low :
    Fault (Twin.start false) 819 ∧ first (Twin.start false) 16381 :=
  verify initial.1

theorem high :
    Fault (Twin.start true) 814 ∧ first (Twin.start true) 16281 :=
  verify initial.2

private theorem edited :
    Certificate (Twin.payload false true) 695 34 ∧
    Certificate (Twin.payload true false) 774 33 := by decide +kernel

theorem raised :
    Fault (Twin.branch false true) 695 ∧ first (Twin.branch false true) 13908 :=
  verify edited.1

theorem lowered :
    Fault (Twin.branch true false) 774 ∧ first (Twin.branch true false) 15481 :=
  verify edited.2


end Port

end Rule30.Copper.GuardHarbor
