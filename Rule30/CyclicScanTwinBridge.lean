import Rule30.CyclicScanTwinLanes

/-! A two-way connection between the two high Trio cells and four of
the five eight-cell packets. All western targets and eastern tails are free. -/
namespace Rule30.CyclicScan.Twin
open ForwardLoom.Braid
open Routing (Op)
open Routing.Op (LeftEq Pins readied)
open Trio (Holds stored)
open Two.Feedback Two.Feedback.Control
set_option Elab.async false

abbrev Bits := Bool × Bool
def take (z : Bits) : Five.State := [0,4,1,3][2*z.1.toNat+z.2.toNat]!
def place (z : Bits) : Five.State := [0,3,1,4][2*z.1.toNat+z.2.toNat]!
def unpack (i : Five.State) : Bits :=
  [(false,false),(true,false),(false,false),(true,true),(false,true)][i.val]!

theorem restore : ∀a b : Bool, unpack (take (a,b))=(a,b) := by decide +kernel

def enter : Op := ⟨18,25,10527612,13⟩
def leave (s : Bool) : Op := ⟨9,17,130716 ^^^ (!s).toNat,9⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem enterSafe : enter.Safe := by
  apply protectedOp (by decide) (by decide)
  decide +kernel

theorem leaveSafe (s : Bool) : (leave s).Safe := by
  have g : ∀k : Bool,∀a : Fin 2,shield (leave k) a.val=true := by decide +kernel
  exact protectedOp (by change 9≤9;decide) (by change 17≤2*9;decide) (g s)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
theorem enterTest (a b : Bool) : ∀j : Fin 256,
    Relay.test enter 11 8 (stored a b true) (Five.packet (take (a,b))) j.val=true := by
  have h : ∀i k : Bool,check enter 11 8 (stored i k true) (Five.packet (take (i,k))) 8=true := by
    decide +kernel
  exact tested (k:=8) (by decide) (h a b)

theorem leaveTest (a b s : Bool) : ∀j : Fin 16,
    Relay.test (leave s) 8 11 (Five.packet (place (a,b))) (stored a b s) j.val=true := by
  have h : ∀i k s : Bool,check (leave s) 8 11 (Five.packet (place (i,k))) (stored i k s) 4=true := by
    decide +kernel
  exact tested (k:=4) (by change 17+(8+4)-2*9=11;decide) (h a b s)

variable {x y : Row} {a b s : Bool}

theorem gather (l : LeftEq x (enter.load y)) (h : Holds x a b true) :
    Five.Held (after x 18 (-7)) y (take (a,b)) := by
  obtain ⟨f,g⟩ := readied enterSafe l
  rw [show after x 18 (-7)=enter.turn x from (turn enter x (-7) (by decide)).symm]
  exact ⟨g, Relay.act (k:=8) f h (by decide) (enterTest a b)⟩

theorem scatter (h : Five.Held x ((leave s).load y) (place (a,b))) :
    LeftEq (after x 9 (-8)) y ∧ Holds (after x 9 (-8)) a b s := by
  obtain ⟨f,g⟩ := readied (leaveSafe s) h.base
  rw [show after x 9 (-8)=(leave s).turn x from
    (turn (leave s) x (-8) (by change (9:Int)-17= -8;decide)).symm]
  exact ⟨g, Relay.act (k:=4) f h.data (by change 11+2*9≤17+(8+4);decide) (leaveTest a b s)⟩

end Rule30.CyclicScan.Twin
