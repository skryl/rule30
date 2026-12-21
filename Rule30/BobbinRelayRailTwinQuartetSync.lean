import Rule30.BobbinRelayRailTwinQuartetRun

/-! Equal-duration programs address the four labels separately.
The same three swaps, four turns and one carry occur in each
conditional increment. Their physical order selects the condition. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
open RingScan Carry Shadow.Control Counter Growth
open Op (swap turn carry)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def charge : Label → List Op
  | .a => [swap,turn,swap,turn,swap,carry,turn,turn]
  | .b => [swap,turn,swap,turn,swap,turn,turn,carry]
  | .c => [swap,turn,swap,carry,turn,turn,swap,turn]
  | .d => [swap,turn,swap,turn,swap,turn,carry,turn]

theorem conditional (test j : Label) :
    span (charge test)=1810 ∧ ticks (charge test)=1350 ∧
    label (charge test) j=j ∧ raise (charge test) j=(if j=test then 1 else 0) := by
  cases test <;> cases j <;> decide +kernel

variable {x s : Tape} {n i : Nat} {j : Label}

theorem chargeAt (test : Label) (h : AtLabel x n i j) (d : drop x n=load (charge test) s) :
    AtLabel (steps x 1350) (n+1810) (i+if j=test then 1 else 0) j ∧
    drop (steps x 1350) (n+1810)=s := by
  obtain ⟨a,b,c,e⟩ := conditional test j
  have p := execute _ h d
  rwa [a,b,c,e] at p

def first : Bool → Label
  | false => .a
  | true => .c

def selector : Bool → List Op
  | false => [swap,swap,swap,turn,turn,turn,turn]
  | true => [turn,swap,turn,turn,swap,turn,swap]

def input : Bool → Bool → Label
  | false,false => .a
  | false,true => .b
  | true,false => .c
  | true,true => .d

theorem select (a b : Bool) :
    span (selector b)=1120 ∧ ticks (selector b)=839 ∧
    label (selector b) (first a)=input a b ∧ raise (selector b) (first a)=0 := by
  cases a <;> cases b <;> decide +kernel

theorem selectAt {a : Bool} (b : Bool) (h : AtLabel x n i (first a))
    (d : drop x n=load (selector b) s) :
    AtLabel (steps x 839) (n+1120) i (input a b) ∧
    drop (steps x 839) (n+1120)=s := by
  obtain ⟨v,w,c,e⟩ := select a b
  have p := execute _ h d
  rwa [v,w,c,e,Nat.add_zero] at p

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet
