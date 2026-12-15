import Rule30.HiddenTileWillowPatch

/-! The first eight turns put the same state at the mouth on
both branches. The next four turns are selected by one site. -/
namespace Rule30.HiddenTile.Willow
open Two.Feedback
open Two.Feedback.Control
open Two.Feedback.Five (packet State Held)
open Routing.Op (LeftEq)
open Recurrent (frame)

def lead (b : Bool) := if b then [284738, 440031, 456300, 240552, 482990, 341973, 438428, 341973] else [135567, 132818, 383169, 369237, 434214, 220359, 271663, 132818]
def key (b : Bool) := if b then 131157 else 131413
def trail (b : Bool) := [key b,140453,140453,140453]
def program (b : Bool) := lead b ++ trail b
def plate (b : Bool) := if b then
    0x8b085b71135cf3d320e04a3a086e554c9fa2949522cdc42ff2ab17ac1
  else 0x4231f33426366aff01319a18edbca19217d4460c00e8295bbf5d72fbf
def gate (b : Bool) := if b then 0x400ab10dfeb0877be3f else 0x402ab10dfeb0877be3f

abbrev Slot := Fin 4
def encode (i : Slot) : State := [0,1,2,4][i.val]!
def held (i : Slot) : State := [3,1,2,4][i.val]!
def result (b : Bool) (i : Slot) : State :=
  if b then [4,0,2,3][i.val]! else [2,3,4,1][i.val]!

set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

theorem lead.safe (b : Bool) : (lead b).all Dense.safe=true := by cases b <;> decide +kernel
theorem trail.safe (b : Bool) : (trail b).all Dense.safe=true := by cases b <;> decide +kernel
theorem program.safe (b : Bool) : (program b).all Dense.safe=true := by
  rw [program,List.all_append,lead.safe,trail.safe];rfl

theorem plate.valid (b : Bool) : accepts (plate b) (program b)=true := by cases b <;> decide +kernel
theorem gate.valid (b : Bool) : accepts (gate b) (trail b)=true := by cases b <;> decide +kernel

variable {x y : Row} {b : Bool}

theorem input (g : LeftEq x (Dense.load (program b) y)) : Strip x (-228) 228 (plate b) := by
  have p := certificate (program.safe b) (plate.valid b) g
  rwa [show (program b).length=12 by cases b <;> rfl] at p

theorem active (g : LeftEq x (Dense.load (trail b) y)) : Strip x (-76) 76 (gate b) :=
  certificate (trail.safe b) (gate.valid b) g

end Rule30.HiddenTile.Willow
