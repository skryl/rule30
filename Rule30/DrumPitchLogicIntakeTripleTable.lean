import Rule30.DrumPitchLogicIntakeTripleRoute

/-! The third bit is an initial site at +92. It survives two
complete cards, 1,471 or more cells east of the command boundary.
Both transfers preserve the result computed by the preceding card. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Triple
open Packet
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

def seed (a c d : Bool) := Pair.seed a c ^^^ Pair.mask 99 (!d)
def middle := Pair.route ++ Radix.slot Pair.card
def wake (a c d : Bool) := Window.runPrefix Pair.start (seed a c d)
def deep (a c d : Bool) := Window.runPrefix middle (wake a c d)

theorem size : middle.length=324 := by
  rw [middle,List.length_append,Pair.lengths.2,Radix.cost]

theorem protectedMiddle : middle.all safe=true := by
  have v := Pair.protectedStart
  rw [Pair.start,List.all_append,Bool.and_eq_true] at v
  rw [middle,List.all_append,Bool.and_eq_true]
  exact ⟨Pair.protectedRoute,v.2⟩

theorem initial : ∀a c d, agree 26 (seed a c d) (packet a false)=true ∧
    (seed a c d).testBit 22=a ∧ (seed a c d).testBit 61=c ∧ (seed a c d).testBit 99=d := by
  decide +kernel

def edge (a c : Bool) : Nat :=
  if a then (if c then 1472 else 1560) else (if c then 1619 else 1471)

abbrev Valid (a c d : Bool) :=
  Window.check (mk c a) 0 Pair.route (wake a c d)=true ∧
  agree (edge a c) (deep a c d) (deep a c false)=true ∧
  (deep a c d).testBit (edge a c)=xor (a || !c) d ∧
  Window.check (mk d (xor a c)) 0 route (deep a c d)=true

-- Reduce the eight large cones separately to limit peak memory.
private theorem pass000 : Valid false false false := by decide +kernel
private theorem pass001 : Valid false false true := by decide +kernel
private theorem pass010 : Valid false true false := by decide +kernel
private theorem pass011 : Valid false true true := by decide +kernel
private theorem pass100 : Valid true false false := by decide +kernel
private theorem pass101 : Valid true false true := by decide +kernel
private theorem pass110 : Valid true true false := by decide +kernel
private theorem pass111 : Valid true true true := by decide +kernel

theorem checked (a c d : Bool) : Valid a c d := by
  cases a <;> cases c <;> cases d
  · exact pass000
  · exact pass001
  · exact pass010
  · exact pass011
  · exact pass100
  · exact pass101
  · exact pass110
  · exact pass111

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Triple
