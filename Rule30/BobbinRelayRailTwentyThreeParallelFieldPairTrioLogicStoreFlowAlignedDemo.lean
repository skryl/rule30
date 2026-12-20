import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowAlignedClear

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A zero reload uses just one raw input. At positive counts the same physical instruction decrements the counter.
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

namespace Aligned
open Field.Crystal

def reload : Op :=
  ⟨fun p => if p.1 then (if p.2 then 2 else 1) else 0, fun p => !p.1⟩

def value (i : Nat) (b : Bool) := if i=0 then b.toNat else i-1

theorem effect (i : Nat) (b : Bool) :
    reload.allowed i (decide (i=0)) b ∧
    reload.update i (decide (i=0)) b=value i b ∧
    reload.next (decide (i=0),b)=decide (i≠0) := by
  cases i <;> cases b <;> simp [Op.allowed,Op.update,value,reload]

theorem transition (hi : i≤4) (hn : 2≤n) (h : Running x n i false)
    (d : drop x n=load isZero (reload.stock b s)) :
    Running (steps x 4092) (n+5984) (value i b) (decide (i≠0)) ∧
    drop (steps x 4092) (n+5984)=s := by
  obtain ⟨ok,u,v⟩ := effect i b
  rw [←u,←v]
  exact dispatch reload b hi hn h d ok

def entrySize (i : Nat) := 16+56*i

theorem fixed (i : Nat) : Prefix (Machine.Fixed.load i false) (entrySize i) := by
  constructor
  · exact fun s => (Machine.Fixed.launch i false s).2
  intro s t j l
  have e : Prefix (Machine.Fixed.supply i false) (16+56*i) := by
    have r : Prefix (Machine.Fixed.preload i) (56*i) := by
      clear l
      induction i with
      | zero => exact append []
      | succ i ih =>
        rw [Nat.mul_succ,Nat.add_comm (56*i) 56]
        exact (prefixLength Select.finish).thenDo ih
    exact (Logic.fixed _ 16).thenDo r
  exact Machine.Fixed.tickSame (e.same _ _) (12*(2*i)) j l

def init (i : Nat) (b : Bool) :=
  Machine.Fixed.load i false (load isZero (reload.stock b (prefixTape [false] empty)))

def inputRay (i : Nat) := entrySize i+676+985
def endRay (i : Nat) := entrySize i+5984+10

theorem one (i : Nat) (b : Bool) :
    steps (init i b) 2=RingScan.replace (steps (init i false) 2) (inputRay i) b := by
  rw [init,init,stock,stock,Op.stock,Op.stock,Op.moveReserve,Op.moveReserve]
  exact reload.switch ((fixed i).thenDo rawSize) b false _

theorem read (hi : i≤4) (b : Bool) :
    steps (init i b) (2+4105) (endRay i)=decide (value i b=0) := by
  have t := Machine.Fixed.launch i false (load isZero (reload.stock b (prefixTape [false] empty)))
  obtain ⟨u,v⟩ := transition hi (by omega) t.1 t.2
  have y := terminal (fun _ : Unit => false) [] ⟨value i b,decide (i≠0)⟩ (by omega) u v trivial
  rw [←steps_add] at y
  exact y

def frame0 (i : Nat) (b : Bool) :=
  Rec.concat (steps (init i b) 2) (endRay i+1) empty
def row (i : Nat) (b : Bool) := RingScan.row (frame0 i b)

theorem clipped (i : Nat) (b : Bool) (z : Int) (h : z< -↑(endRay i) ∨ 0<z) :
    row i b z=false := by
  rw [row,RingScan.row]
  split
  · rfl
  rw [frame0,Rec.concat,if_neg (by omega)]
  rfl

theorem literal (i : Nat) (b : Bool) (z : Int) :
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

theorem physical (hi : i≤4) (b : Bool) :
    Rule30.run (row i b) 4105 (4105-↑(endRay i))=decide (value i b=0) := by
  have h : ∀j<endRay i+1,frame0 i b j=steps (init i b) 2 j := fun _ l => if_pos l
  have m := Machine.Fixed.tickSame h 4105 (endRay i) (by omega)
  rw [←steps_add,read hi] at m
  have y := congrFun (run_eq (frame0 i b) 4105) (endRay i)
  rw [m] at y
  exact y

end Aligned

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
