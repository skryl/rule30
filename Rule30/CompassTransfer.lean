import Rule30.CompassPort

/-!
The delayed XOR selects which way a register travels. The same bit
emerges at a common input port and enters a list of further commands.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port
open Motion (Tape Left)
open Reflect (Live Cmd)
open ReturnMemory (In Out)
open Ruler

def load (y : Tape) := Sensor.receiver (Fork.tape y)

def latch (q : Nat) : Int := ↑(start q)-1
def pivot (q : Nat) : Int := ↑(start q)-27

def applyBit (x : Row) (j : Int) (b : Bool) : Row := fun k =>
  if k=j then b else x k

variable {x : Row} {j : Int} {b d : Bool} {q c : Nat} {y : Tape}

theorem pick (h : Left x (j-1) (load y)) :
    let b := x j
    In (run x 30) (j-20) true ↔ b=true := by
  have a := Sensor.raw (j:=j-1) (y:=Fork.tape y) h
  rw [Int.sub_add_cancel] at a
  have u := (Fork.select a).path.1
  rw [← run_add,show j-1-12-7=j-20 by omega] at u
  simpa using u

theorem choose (h : Left x (j-1) (load y)) :
    Out (run x 30) (j-12) false ↔ x j=false := by
  have a := Sensor.raw (j:=j-1) (y:=Fork.tape y) h
  rw [Int.sub_add_cancel] at a
  have u := (Fork.select a).out_iff
  rw [← run_add,show j-1-12-7+8=j-12 by omega] at u
  simpa using u

theorem deliver (h : Left x (j-1) (load y)) :
    Reflect.Live (run x 40) (j-26) (x j) y := by
  have a := Sensor.raw (j:=j-1) (y:=Fork.tape y) h
  have u := Fork.resume a
  rw [← run_add,Int.sub_add_cancel,Bool.not_not,show j-1-12-13=j-26 by omega] at u
  exact u

theorem source.left (lo : 9*q+3≤c) :
    Left (run (source d q c (load y)) (start q)) (latch q-1) (load y) := by
  rw [latch,show (↑(start q):Int)-1-1=↑(start q)-2 by omega]
  exact source.prepared lo

theorem source.value (lo : 9*q+3≤c) :
    run (source d q c y) (start q) (latch q)=answer d q c := by
  rw [show latch q=↑(delay q) by unfold latch start;omega]
  exact (source.gate lo).2.2.2

theorem source.routes (lo : 9*q+3≤c) :
    let z := run (source d q c (load y)) (start q+30)
    (In z (latch q-20) true ↔ answer d q c=true) ∧
    (Out z (latch q-12) false ↔ answer d q c=false) := by
  have a := source.left (y:=y) (d:=d) lo
  dsimp only
  rw [run_add,choose a,← source.value (y:=load y) lo]
  exact ⟨pick a,Iff.rfl⟩

theorem source.out (lo : 9*q+3≤c) :
    Reflect.Live (run (source d q c (load y)) (start q+40)) (pivot q) (answer d q c) y := by
  have e := deliver (source.left (y:=y) (d:=d) lo)
  rw [← run_add,show latch q-26=pivot q by unfold latch pivot;omega,source.value lo] at e
  exact e

theorem test (h : Left x (j-1) (load y)) (b : Bool) :
    Reflect.Live (run (applyBit x j b) 40) (j-26) b y := by
  have e : Left (applyBit x j b) (j-1) (load y) := by
    intro i
    rw [applyBit,if_neg (by omega),h i]
  have a := deliver e
  rwa [show applyBit x j b j=b by simp [applyBit]] at a

theorem source.handoff (lo : 9*q+3≤c) (b : Bool) :
    let z := run (source d q c (load y)) (start q)
    Reflect.Live (run (applyBit z (latch q) b) 40) (pivot q) b y := by
  dsimp only
  rw [show pivot q=latch q-26 by unfold pivot latch;omega]
  exact test (source.left lo) _

def readGate (a : Bool) (r : Nat) : Cmd := ⟨Reflect.Gate.test a,r⟩

theorem nand (d a : Bool) (q c r : Nat) (y : Tape) (lo : 9*q+3≤c) :
    let z := source d q c (load ((readGate a r).load y))
    let m := start q+40
    run z m (pivot q-3)=a ∧ run z m (pivot q+1)=answer d q c ∧
    run z (m+(177+70*r)) (pivot q+1)=(!(a && answer d q c)) := by
  dsimp only
  have e := source.out (d:=d) (y:=(readGate a r).load y) lo
  exact ⟨Reflect.trigger e.left,e.read,by
    rw [run_add,show 177+70*r=(readGate a r).ticks by
      change 177+70*r=7+10*(15+6*r)+20+10*r
      omega]
    exact e.next.read.trans (Reflect.Gate.nand_ok a _)⟩

end Rule30.Rotor.Front.Pair.Compass.Port
