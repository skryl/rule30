import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowHalfLiteral
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowAlignedDemo

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A finite six-state input with a literal pin. A single fixed-time bit reads the zero predicate after the complete rotation.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Half.Demo
open Field.Crystal

def init (i : Nat) (b : Bool) :=
  Machine.Fixed.load i false (select b (prefixTape [false] empty))

def inputRay (i : Nat) := Aligned.entrySize i+1571
def endRay (i : Nat) := Aligned.entrySize i+16510+10

theorem one (i : Nat) (b : Bool) :
    steps (init i b) 1=RingScan.replace (steps (init i false) 1) (inputRay i) b :=
  selectPin (Aligned.fixed i) b false _

theorem read (hi : i≤5) (b : Bool) :
    steps (init i b) (1+11329) (endRay i)=decide (rotate i b=0) := by
  have t := Machine.Fixed.launch i false (select b (prefixTape [false] empty))
  obtain ⟨u,v⟩ := turn hi (by omega) t.1 t.2
  have y := terminal (fun _ : Unit => false) [] ⟨rotate i b,false⟩ (by omega) u v trivial
  rw [←steps_add] at y
  exact y

def frame0 (i : Nat) (b : Bool) :=
  Rec.concat (steps (init i b) 1) (endRay i+1) empty
def row (i : Nat) (b : Bool) := RingScan.row (frame0 i b)

theorem clipped (i : Nat) (b : Bool) (z : Int) (h : z< -↑(endRay i) ∨ 0<z) :
    row i b z=false := by
  rw [row,RingScan.row]
  split
  · rfl
  rw [frame0,Rec.concat,if_neg (by omega)]
  rfl

theorem pin (i : Nat) (b : Bool) (z : Int) :
    row i b z=if z= -↑(inputRay i) then b else row i false z := by
  rw [row,row,RingScan.row,RingScan.row]
  have h : inputRay i≤endRay i := by unfold inputRay endRay;omega
  by_cases d : z= -↑(inputRay i)
  · rw [if_pos d,if_neg (by omega),frame0,Rec.concat,if_pos (by omega),
      one,RingScan.replace,if_pos (by omega)]
  rw [if_neg d,frame0,frame0,Rec.concat,Rec.concat,one,RingScan.replace,if_neg (show ¬(-z).toNat=inputRay i by
    intro e
    have p : (0:Nat)<inputRay i := by unfold inputRay;omega
    omega)]

theorem physical (hi : i≤5) (b : Bool) :
    Rule30.run (row i b) 11329 (11329-↑(endRay i))=decide (rotate i b=0) := by
  have h : ∀j<endRay i+1,frame0 i b j=steps (init i b) 1 j := fun _ l => if_pos l
  have m := Machine.Fixed.tickSame h 11329 (endRay i) (by omega)
  rw [←steps_add,read hi] at m
  have y := congrFun (run_eq (frame0 i b) 11329) (endRay i)
  rw [m] at y
  exact y

end Half.Demo

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
