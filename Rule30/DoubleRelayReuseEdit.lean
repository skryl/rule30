import Rule30.DoubleRelayReuseTile

/-! Three one-site tests in the same operating circuit. Changing
any one of these sites changes the next command and preserves every
lower cell at the handoff. -/
namespace Rule30.Two.Feedback.Five.OutPort.Reuse
open Ruler Routing.Op

inductive Cut where
  | east
  | command
  | main

def Cut.date : Cut → Nat
  | .east => 11
  | .command => 13
  | .main => 40

def Cut.ray : Cut → Int
  | .east => 50
  | .command => 46
  | .main => 4

def Cut.relative (k : Cut) : Int := k.ray+k.date-68

def Cut.changed (k : Cut) (x : Row) :=
  Recurrent.toggle (frame (view x) k.date) k.ray

def Cut.exit (k : Cut) (x : Row) := frame (k.changed x) (42-k.date)

theorem Cut.placement (k : Cut) (x : Row) (j : Int) :
    k.changed x j=Recurrent.toggle (run x k.date) k.relative (j+k.date-68) := by
  unfold changed Recurrent.toggle relative frame view
  rw [Recurrent.translate]
  split <;> split <;> first | rfl | omega

private theorem editEq (x : Row) (i : Int) :
    Recurrent.toggle x i=put x i (!(x i)) := by
  funext j
  simp only [Recurrent.toggle,put]
  split <;> simp_all

variable {x y : Row} {b : Bool}

theorem eastSwitch (v : Loaded (view x) (odd b) true (x 0)) :
    Cut.east.exit x=frame (outcome b x (x 0) (x 0)) 2 := by
  obtain ⟨u,l,_,h,_⟩ := v.written
  have e := (v.control (stored b) (x 0) (x 0)).2.2.1
  have r : put (issue (frame (view x) 11) (stored b) (x 0)) 46 (x 0)=
      issue (frame (view x) 11) (stored b) (x 0) :=
    (congrArg (put _ 46) e.symm).trans (putSelf _ _)
  rw [outcome,before,stage,r,issue,repack,stored,←u,←l,putSelf,putSelf]
  rw [Cut.exit,Cut.changed,Cut.date,Cut.ray,editEq,h,Bool.not_not,←Ruler.add,←Ruler.add]

theorem commandSwitch (v : Loaded (view x) (odd b) true (x 0)) :
    Cut.command.exit x=frame (outcome b x (!(x 0)) (x 0)) 2 := by
  have e := v.twice.2.2.2.2.2.2.1
  rw [outcome,before,stage,stored,v.restore,Cut.exit,Cut.changed,Cut.date,Cut.ray,
    editEq,e,Bool.not_not,←Ruler.add]

theorem Cut.switch (a : LeftEq x (install b y)) (g : x 1=true) (k : Cut) :
    LeftEq (k.exit x) y ∧ k.exit x 0=(!(b ^^ x 0)) ∧ k.exit x 1=true := by
  have applyCmd (e : Bool) :
      let z := frame (outcome b x e (x 0)) 2
      LeftEq z y ∧ z 0=(!(b ^^ x 0)) ∧ z 1=true := by
    have z := (useSign a g e (x 0)).2.2
    have t : (!sign (stored b) (x 0))=(!(b ^^ x 0)) := by cases b <;> cases x 0 <;> rfl
    rw [t] at z
    exact z
  have v := (send a g).1
  cases k with
  | east => rw [eastSwitch v.input];exact applyCmd _
  | command => rw [commandSwitch v.input];exact applyCmd _
  | main =>
    have u := (steer a g (!(x 0)) (!(x 0)) (b ^^ x 0)).2.2
    rw [actual a g] at u
    rw [Cut.exit,Cut.changed,Cut.date,Cut.ray,editEq,v.high,action]
    exact u

end Rule30.Two.Feedback.Five.OutPort.Reuse
