import Rule30.LampStopCarrier29FanForce

/-! One ray carries four successive outputs. A single generated XOR flip reverses every later sample on it. -/
namespace Rule30.LampStop.Carrier29.Fan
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
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

variable {x : Row} {n t h : Nat} {b : Bool}

def ray (n : Nat) : Int := -↑(n+60:Nat)

def Names (x : Row) (t n : Nat) (g b : Bool) :=
  frame x (t+43) (ray n)=(g ^^ b) ∧ frame x (t+44) (ray n)=(!g) ∧
  frame x (t+45) (ray n)=g ∧ frame x (t+48) (ray n)=(!(g && b))

theorem names {g : Bool} (f : ∀op,frame x (t+age op) (site n op)=gate op g b) :
    Names x t n g b := by
  have a := f 6
  have d := f 5
  have c := f 10
  have e := f 7
  have r : gate 6 g b=(g ^^ b) ∧ gate 5 g b=(!g) ∧ gate 10 g b=g ∧
      gate 7 g b=(!(g && b)) := by cases g <;> cases b <;> decide
  exact ⟨a.trans r.1,d.trans r.2.1,c.trans r.2.2.1,e.trans r.2.2.2⟩

theorem Gates.names (h : Gates x t n h' b) :
    Names x t n (decide (h'=0)) b ∧ Names x (t+29*h') n true b :=
  ⟨Fan.names (fun op => (h op).1),Fan.names (fun op => (h op).2)⟩

def flip (x : Row) (t n : Nat) : Row :=
  let z := frame x (t+43)
  Quad.Pulse.Beat.Toggle.Meet.force z (n+60) (!z (ray n))

theorem single (x : Row) (t n : Nat) (j : Int) :
    flip x t n j=(if j=ray n then !frame x (t+43) j else frame x (t+43) j) := by
  by_cases l : j=ray n
  · rw [l,flip,Quad.Pulse.Beat.Toggle.Meet.force,ray,if_pos rfl]
  exact (if_neg l).trans (if_neg l).symm

theorem reverse (x : Row) (t n s : Nat) :
    frame (flip x t n) s (ray n)=(!frame x (t+43+s) (ray n)) := by
  have f : Rightmost (flip x t n) (frame x (t+43)) (ray n) := by
    refine ⟨?_,fun j l => by rw [single,if_neg (by omega)]⟩
    rw [single,if_pos rfl]
    cases frame x (t+43) (ray n) <;> decide
  rw [Ruler.add]
  exact (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ (Ruler.front f s).1

theorem chain (a : Gates x t n h b) :
    let g := decide (h=0)
    let y := flip x t n
    frame x (t+43) (ray n)=(g ^^ b) ∧
    frame y 1 (ray n)=g ∧ frame y 2 (ray n)=(!g) ∧ frame y 5 (ray n)=(g && b) ∧
    frame y (29*h+5) (ray n)=b := by
  have d := a.names.1
  have e := a.names.2
  dsimp only
  refine ⟨d.1,?_⟩
  rw [reverse,reverse,reverse,reverse,
    show t+43+1=t+44 by omega,show t+43+2=t+45 by omega,show t+43+5=t+48 by omega,
    show t+43+(29*h+5)=t+29*h+48 by omega,d.2.1,d.2.2.1,d.2.2.2,e.2.2.2]
  simp

end Rule30.LampStop.Carrier29.Fan
