import Rule30.LampStopCarrier29RimQuarterDuetBridgeCascade

/-! Autonomous repeated conditional instructions on two neighboring pairs.
The only starting condition on the receiver is its first four rays at age
eight. A one-cell diagnostic exchanges both arithmetic choices. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
namespace Tap

def trial (i : Nat) := 8*i+6
def dateAt (i : Nat) := 464*trial i+8
def high (i : Nat) := decide (i%2=0)
def input (i : Nat) := 2*(high i).toNat

variable {x : Row} {n i r : Nat} {b : Bool}

theorem which (i : Nat) : bitAt (4*i+3)=high i := by
  rw [bitAt,high,decide_eq_decide]
  omega

theorem ready (a : Working x n r b) (v : cells x n=((true,true),(false,false)))
    (h : trial i≤r) :
    let z := frame x (dateAt i)
    z (-↑(n+9:Nat))=true ∧ z (-↑(n+10:Nat))=decide (trial i<r) ∧
      rest z n=0 ∧ atRay z (n+13)=(false,high i) := by
  have q : 2*(4*i+3)=trial i := by unfold trial;omega
  have f := bits (ahead (j:=4*i+3) a (by omega)) false
  have g := phase4 (i:=4*i+3) a v (by omega)
  dsimp only at f g
  rw [q,←Ruler.add,Bool.xor_false,show (decide (0<r-trial i))=decide (trial i<r) by
    rw [decide_eq_decide];omega] at f
  rw [q,which,show 3-(4*i+3)%4=0 by omega,atEight,cells,←Ruler.add] at g
  exact ⟨f.1,f.2,g.1,g.2⟩

theorem chosen (a : Working x n r b) (v : cells x n=((true,true),(false,false)))
    (h : trial i≤r) (edit : Bool) :
    let y := change (frame x (dateAt i)) n edit
    let live := decide (trial i<r) ^^ edit
    rest (frame y 1) n=pulse live 0 ∧
    rest (frame y 1) (n+2)=input i ∧ rest (frame y 2) (n+2)=pulse live (input i) := by
  obtain ⟨l,u,e,g⟩ := ready a v h
  let y := change (frame x (dateAt i)) n edit
  have p : y (-↑(n+9:Nat))=true := by
    cases edit
    · exact l
    rw [show y=change (frame x (dateAt i)) n true by rfl,change,if_pos rfl,if_neg (by omega),l]
  have k : y (-↑(n+10:Nat))=(decide (trial i<r) ^^ edit) := by
    cases edit
    · rw [Bool.xor_false];exact u
    rw [show y=change (frame x (dateAt i)) n true by rfl,change,if_pos rfl,if_pos rfl,
      u,Bool.xor_true]
  have f : rest y n=0 ∧ atRay y (n+13)=(false,high i) := by
    cases edit
    · exact ⟨e,g⟩
    rw [show y=change (frame x (dateAt i)) n true by rfl]
    unfold rest atRay
    simp only [change,if_true,
      if_neg (show (-↑(n+11:Nat):Int)≠ -↑(n+10:Nat) by omega),
      if_neg (show (-↑(n+11+1:Nat):Int)≠ -↑(n+10:Nat) by omega),
      if_neg (show (-↑(n+13:Nat):Int)≠ -↑(n+10:Nat) by omega),
      if_neg (show (-↑(n+13+1:Nat):Int)≠ -↑(n+10:Nat) by omega)]
    exact ⟨e,g⟩
  have z := cascade (x:=y) (n:=n) (by rw [p];rfl) f.1 f.2
  rw [k] at z
  exact z

theorem physical (a : Working x n r b) (v : cells x n=((true,true),(false,false)))
    (h : trial i≤r) :
    let t := dateAt i
    let live := decide (trial i<r)
    frame x t (-↑(n+10:Nat))=live ∧
    rest (frame x (t+1)) n=pulse live 0 ∧
    rest (frame x (t+1)) (n+2)=input i ∧
    rest (frame x (t+2)) (n+2)=pulse live (input i) := by
  have z := chosen a v h false
  dsimp only at z ⊢
  rw [Bool.xor_false] at z
  rw [Ruler.add,Ruler.add x (dateAt i) 2]
  exact ⟨(ready a v h).2.1,z⟩

theorem different (a : Working x n r b) (v : cells x n=((true,true),(false,false)))
    (h : trial i≤r) :
    let t := dateAt i
    let y := change (frame x t) n true
    rest (frame y 1) n≠rest (frame x (t+1)) n ∧
    rest (frame y 2) (n+2)≠rest (frame x (t+2)) (n+2) := by
  have g := physical a v h
  have f := chosen a v h true
  dsimp only
  rw [g.2.1,g.2.2.2,f.1,f.2.2,input]
  cases high i <;> cases decide (trial i<r) <;> decide

end Tap
end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
