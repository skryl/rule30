import Rule30.BobbinRelayRailTwentyThreeParallelFieldReturnSteps

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Return
open RingScan Carry
open Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open Ripple (history)
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000
set_option Elab.async false
set_option exponentiation.threshold 2048

/-!
A clock boundary has 28 possible states if a two-pulse return is
to remain possible at arbitrary width. The strings in this table
are stored in inverse scan order. At most two choices of the next
initial cell can lead to another state.
-/

abbrev Index := Fin 28

def label (r : Index) : Trace :=
  match r.val with
  | 0 => digits "022102212002"
  | 1 => digits "021221202221"
  | 2 => digits "020212102120"
  | 3 => digits "022121221210"
  | 4 => digits "212020212122"
  | 5 => digits "202210202021"
  | 6 => digits "102122102212"
  | 7 => digits "221212002121"
  | 8 => digits "212121002020"
  | 9 => digits "120202221212"
  | 10 => digits "202020002210"
  | 11 => digits "022102120202"
  | 12 => digits "102210002122"
  | 13 => digits "212002022102"
  | 14 => digits "002122221212"
  | 15 => digits "202221021221"
  | 16 => digits "221212120202"
  | 17 => digits "102120020212"
  | 18 => digits "120202022102"
  | 19 => digits "221210022121"
  | 20 => digits "212122212020"
  | 21 => digits "202021202210"
  | 22 => digits "102212102122"
  | 23 => digits "002121221212"
  | 24 => digits "002020212121"
  | 25 => digits "002210202020"
  | 26 => digits "002122102210"
  | _ => digits "221212002122"

def route (r : Index) (b : Bool) : Option Index :=
  match r.val,b with
  | 0,false => some 1
  | 1,false => some 2
  | 2,false => some 3
  | 3,true => some 4
  | 4,false => some 5
  | 5,true => some 6
  | 6,false => some 7
  | 7,false => some 8
  | 7,true => some 9
  | 8,false => some 10
  | 9,true => some 11
  | 10,true => some 12
  | 11,true => some 13
  | 12,true => some 14
  | 13,false => some 15
  | 14,true => some 16
  | 15,true => some 17
  | 16,true => some 18
  | 17,false => some 19
  | 18,true => some 0
  | 19,false => some 20
  | 20,false => some 21
  | 21,true => some 22
  | 22,true => some 23
  | 23,false => some 24
  | 23,true => some 16
  | 24,false => some 25
  | 25,false => some 26
  | 26,true => some 27
  | 27,true => some 9
  | _,_ => none

theorem start : label 0=history := rfl

theorem unique : ∀r : Index,label r=history → r=0 := by decide +kernel

theorem forward : ∀r : Index,∀b : Bool,∀j : Index,
    route r b=some j → result (label r) b=b ∧ Profile.cross (label r) b=label j := by
  decide +kernel

def viable : Nat → Trace → Bool
  | 0,_ => true
  | n+1,t =>
    (result t false == false && viable n (Profile.cross t false)) ||
    (result t true == true && viable n (Profile.cross t true))

def correct (r : Index) (b : Bool) :=
  match route r b with
  | some _ => true
  | none => !(viable 33 (Profile.cross (doubled (label r)) b))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Return
