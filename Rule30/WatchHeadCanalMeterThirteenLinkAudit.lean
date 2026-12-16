import Rule30.WatchHeadCanalMeterThirteenLinkGate

/-! The frame lists are computed inside Lean and each transition
is checked separately for both choices of the fresh eastern bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
open Two (Data)

set_option maxRecDepth 8000
set_option maxHeartbeats 24000000
set_option Elab.async false

theorem audit : ∀q : Case,∀i : Fin 11,∀z∈frame q i.val,
    (clock (11+i.val)=true ∨ z.testBit 0=false) ∧
    ∀v : Bool,image q i.val z v∈frame q (i.val+1) := by decide +kernel

theorem lockAudit : ∀q : Case,q.val≠3 →
    ∀z∈frame q 11,z%2048∈Canal.safe 9 := by decide +kernel

theorem slots : ∀a b : Bool,∀i : Fin 8,∀z∈frame (ordinary (a,b)) i.val,
    display (fun j => z.testBit j.val) i.val=(Cycle.current (a,b) i.val).tape :=
  by decide +kernel

theorem portAudit : ∀a b : Bool,∀z∈frame (ordinary (a,b)) 8,
    z%64=(if Two.positive (a,b) then 12 else 44) := by decide +kernel

theorem pins : ∀a b : Bool,
    (((base (a,b)).testBit 5,(base (a,b)).testBit 9)=(a,b)) ∧
    (∀z∈frame (ordinary (a,b)) 1,(!z.testBit 6,z.testBit 8)=(a,b)) ∧
    (∀z∈frame (ordinary (a,b)) 2,(z.testBit 5,!z.testBit 9)=(a,b)) := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Link
