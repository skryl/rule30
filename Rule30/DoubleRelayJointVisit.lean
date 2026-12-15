import Rule30.DoubleRelayJointRelay

/-!
A joint test and two actual conditional operations at every visited
tap. One depends on the conjunction of a pulse and the coarse phase.
The other switches between preserving and toggling on each visit.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint
open Ruler

variable (c : Rig)

def parity (m : Nat) := decide (m%2=1)

theorem both (i m : Nat) :
    let x := c.event i m
    let d := c.side i
    let q := c.sense i
    active x d=(q && !parity m) ∧
    branch x d=(parity m ^^ q) ∧
    copied x d=A (c.result i m) := by
  have h : Gate (c.event i m) (c.side i) (c.sense i) := c.gate _ _
  refine ⟨?_,?_,(copy h).1⟩
  · rw [action h,Rig.event,c.input,parity]
    cases c.sense i <;> cases c.side i <;> cases decide (m%2=1) <;> rfl
  rw [(copy h).2,Rig.event,c.input,parity]
  cases c.sense i <;> cases c.side i <;> cases decide (m%2=1) <;> rfl

theorem branches (i m : Nat) :
    branch (c.event i (m+1)) (c.side i)=(!branch (c.event i m) (c.side i)) := by
  rw [(both c i m).2.1,(both c i (m+1)).2.1,parity,parity]
  by_cases e : m%2=1
  · simp [e,show ¬(m+1)%2=1 by omega]
  simp [e,show (m+1)%2=1 by omega]

theorem control (i m : Nat) :
    let x := c.event i m
    let d := c.side i
    let y := flip x d
    B (input y d)=B (input x d) ∧
    (active y d ^^ active x d)=(!parity m) ∧
    earlier y d=earlier x d ∧ branch y d=(!branch x d) := by
  have h : Gate (c.event i m) (c.side i) (c.sense i) := c.gate _ _
  refine ⟨(signal h).1,?_,exchange h⟩
  rw [(signal h).2,Rig.event,c.input,parity]
  cases c.side i <;> cases decide (m%2=1) <;> rfl

/-- The joint test consumes an already written signed bit. Odd distances
use this visit's output. Even distances use the preceding visit's output
whenever the enable is high. -/
theorem reuse (i m : Nat) :
    let d := c.side i
    let z := if d then c.result i (m+1) else c.result i m
    active (c.event i (m+1)) d=(c.sense i && A z) := by
  have h : Gate (c.event i (m+1)) (c.side i) (c.sense i) := c.gate _ _
  obtain ⟨g,e,v,_⟩ := gate h
  dsimp only
  rw [active,toggle g,e,v,c.reload]
  change ((if c.side i then A (c.result i (m+1)) else
    A (c.result i m) ^^ !c.sense i) && c.sense i)=_
  cases c.side i <;> cases c.sense i <;> simp

/-- One prior edit to the written A switches every subsequent branch.
The joint test's toggle is reversed precisely when enabled. -/
theorem persistent (h : 3≤c.p) (i m n : Nat) :
    let u := c.again i m n
    let v := c.event i (m+(n+1))
    let d := c.side i
    (active u d ^^ active v d)=c.sense i ∧
    branch u d=(!branch v d) ∧ copied u d=(!copied v d) := by
  obtain ⟨_,t,a,g,_⟩ := c.feedback h i m n
  have s : Gate (c.event i (m+(n+1))) (c.side i) (c.sense i) := c.gate _ _
  dsimp only at *
  rw [action t,action s,(copy t).2,(copy s).2,(copy t).1,(copy s).1,a,g]
  refine ⟨?_,?_,rfl⟩ <;>
    cases c.side i <;> cases c.sense i <;> cases A (c.event i (m+(n+1))) <;> rfl

def date (i m : Nat) := c.p*(2^i*m)+c.arrival i
def place (i m : Nat) : Int := c.tap i+date c i m

theorem physical (i m t : Nat) (s : Int) :
    frame (c.event i m) t s=run c.x (date c i m+t) (place c i m+s+t) := by
  have g : c.event i m=fun j => frame c.x (date c i m) (j-(-c.tap i)) := by
    funext j
    rw [Rig.event,Rig.view,Rig.phase,date,Ruler.add,show j-(-c.tap i)=j+c.tap i by omega]
  rw [g,frame,Recurrent.translate,←show
      frame c.x (date c i m+t) (s+c.tap i)=run c.x (date c i m+t) (place c i m+s+t) by
        rw [frame,place];congr 1;omega,Ruler.add,frame]
  congr 1;omega

end Rule30.Two.SignedRelay.Restore.Orbit.Joint
