import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicLatchAdder

/-!
All sixteen two-input truth tables at fixed observation dates.
The date selects which function is read. Neither the launch nor the
controller depends on that choice. No claim of physical dispatch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Dual
set_option Elab.async false
set_option maxRecDepth 56000
set_option maxHeartbeats 36000000

def date (m : Fin 16) : Nat :=
  match m.val with
  | 0 => 1
  | 1 => 75
  | 2 => 58
  | 3 => 47
  | 4 => 48
  | 5 => 65
  | 6 => 52
  | 7 => 141
  | 8 => 49
  | 9 => 53
  | 10 => 67
  | 11 => 100
  | 12 => 57
  | 13 => 59
  | 14 => 87
  | _ => 3

theorem dates : ∀m : Fin 16, 0<date m ∧ date m≤141 := by decide +kernel

theorem checked (d e : Bool) : ∀m : Fin 16,
    (register (launch d e) (date m)).testBit 3=m.val.testBit (2*d.toNat+e.toNat) := by
  cases d <;> cases e <;> decide +kernel

theorem allGates (m : Fin 16) (d e : Bool) :
    pin (launch d e) (16*date m) 3=m.val.testBit (2*d.toNat+e.toNat) :=
  (observation d e _).trans (checked d e m)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio.Latch.Dual
