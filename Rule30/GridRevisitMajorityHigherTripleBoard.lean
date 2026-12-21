import Rule30.GridRevisitMajorityHigherScanBreak
import Rule30.GridRevisitMajorityHigherTripleGuard

/-!
The first failed transition of the original weighted scan controls
a fresh arithmetic operation. Its own intermediate bit is essential
at every possible first nonzero pin, with arbitrary higher digits.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever.Sweep.Patch
open Field.Crystal

def rowAt (w : List Nat) (l : Nat) (a : Tape) := Rule30.run (board w l a) (arrival w a)
def entry (w : List Nat) (a : Tape) := place w a-2
def fireTime (w : List Nat) (a : Tape) (k : Nat) := arrival w a+(index k/2+2)
def whereAt (w : List Nat) (a : Tape) (k : Nat) := Triple.site (entry w a) (index k)
def memoryAt (w : List Nat) (a : Tape) (j : Nat) := Dial.cell source (value w a) j

variable {w : List Nat} {l j k m : Nat} {a : Tape}

private theorem rawAt (w : List Nat) (l : Nat) (a : Tape) (j : Nat) (p : Int)
    (h : j≤13+l) (e : p=↑(arrival w a)-↑(port 0 w+j:Nat)) :
    rowAt w l a p=steps (arm w a) (beginAt (value w a)) (port 0 w+j) := by
  rw [rowAt,e,board,Selector.Weighted.tap _ _ _ _ _ (by unfold radius port;omega),
    arm,reference,←steps_add]
  rfl

theorem delivered (b : a 0=false) (h : j≤l) :
    rowAt w l a (entry w a-1-↑j)=memoryAt w a j := by
  have z := ready w a
  rw [b] at z
  have g := (seed z.floor z.arrival z.memory).2.2
  rw [rawAt w l a (13+j) _ (by omega) (by unfold entry place;omega),←Nat.add_assoc]
  exact congrFun g j

theorem triple (b : a 0=false) (h : value w a=power k m) (r : index k+2≤l) :
    Triple.Original (rowAt w l a) (entry w a) (index k) (odd m)
      (memoryAt w a (index k+1)) (memoryAt w a (index k+2)) := by
  have z := ready w a
  rw [b] at z
  have v : Window (arm w a) (port 0 w) 13 word.testBit := by
    intro i hi
    change drop (arm w a) (port 0 w) i=_
    rw [z.memory,load,Crystal.plate,Rec.concat,if_pos hi]
  have g := guard z.floor z.arrival v
  obtain ⟨u,q,_⟩ := seed z.floor z.arrival z.memory
  constructor
  · exact (rawAt w l a 12 _ (by omega) (by unfold entry place;omega)).trans q
  · exact (rawAt w l a 11 _ (by omega) (by unfold entry place;omega)).trans u
  · exact (rawAt w l a 10 _ (by omega) (by unfold entry place;omega)).trans g.2
  · exact (rawAt w l a 9 _ (by omega) (by unfold entry place;omega)).trans g.1
  · intro j hj
    rw [delivered b (by omega),memoryAt,h]
    exact Lever.quiet _ _ hj
  · rw [delivered b (by omega),memoryAt,h,digit]
  · rw [show entry w a-2-↑(index k)=entry w a-1-↑(index k+1:Nat) by omega,
      delivered b (by omega)]
  rw [show entry w a-3-↑(index k)=entry w a-1-↑(index k+2:Nat) by omega,delivered b (by omega)]

theorem branch (b : a 0=false) (h : value w a=power k m) (r : index k+2≤l) :
    let y := Rule30.run (board w l a) (fireTime w a k)
    let p := whereAt w a k
    y p=Triple.originalBit (index k) (odd m) ∧
      Rule30.run y 2 p=Triple.originalOp (index k) (odd m)
        (memoryAt w a (index k+1)) (memoryAt w a (index k+2)) := by
  have g := (triple b h r).branch (skip k)
  dsimp only
  rw [fireTime,run_add]
  exact ⟨g.1,g.2.2⟩

theorem causal (b : a 0=false) (h : value w a=power k (2*m+1)) (r : index k+2≤l) :
    let y := Rule30.run (board w l a) (fireTime w a k)
    let p := whereAt w a k
    let normal := Triple.originalBit (index k) false
    (∀t<index k/2,¬fires w l a (t+1)) ∧ fires w l a (index k/2+1) ∧
      y p=(!normal) ∧ Rule30.step (Triple.put y p normal) (p+1)=(!Rule30.step y (p+1)) ∧
      Rule30.run (Triple.put y p normal) 2 p=(!Rule30.run y 2 p) := by
  have g := triple b h r
  rw [show odd (2*m+1)=true by simp [odd,Nat.add_mod]] at g
  have e := interrupt w a b h (l:=l) (by omega)
  dsimp only
  rw [fireTime,run_add]
  exact ⟨e.1,e.2,g.restore (skip k)⟩

theorem room (w : List Nat) (a : Tape) (h : value w a=power k (2*m+1)) :
    index k+2≤96*w.sum+1 := by have := limit w a h;omega

end Higher.Lever.Sweep.Patch

end Rule30.Grid.Revisit.Majority
