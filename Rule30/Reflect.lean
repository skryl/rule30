import Rule30.RoundTrip

/-!
A left-moving register can turn back to the right. A three-bit control
field at the turn tests equality with 1 and combines that test with
the incoming bit. After the next reflection the result is a NAND.
The alternative command preserves a bit through both reflections.
-/
namespace Rule30.Reflect
open Motion ReturnMemory Center.Cycle

inductive Gate where
  | nand (control : Fin 8)
  | hold

def Gate.front : Gate → List Bool
  | .hold => [true,true,true,false,true]
  | .nand s => [true,s.val.testBit 2,s.val.testBit 1,s.val.testBit 0,false,true]

def Gate.rear : Gate → List Bool
  | .hold => [false,true]
  | .nand _ => [true]

def Gate.script : Gate → Script
  | .hold => words 9 342 9
  | .nand _ => words 7 124 3

def Gate.send : Gate → Bool → Bool
  | .hold,b => !b
  | .nand s,b => b && decide (s.val=1)

def Gate.result (g : Gate) (b : Bool) := !g.send b

def Gate.load (g : Gate) (y : Tape) := place (code (place y g.rear) g.script) g.front

def Gate.test (a : Bool) := Gate.nand ⟨a.toNat,by cases a <;> decide⟩

theorem Gate.nand_ok (a b : Bool) : (Gate.test a).result b=(!(a && b)) := by
  cases a <;> cases b <;> rfl

theorem Gate.holds (b : Bool) : Gate.hold.result b=b := by simp [result,send]

private def accepts (g : Gate) (b : Bool) :=
  pins (scan 13 (pins (outgoing (g.send b)) g.rear) g.script) g.front

set_option maxRecDepth 50000 in
set_option maxHeartbeats 25000000 in
private theorem nand_check : ∀ s : Fin 8, ∀ b : Bool,
    incoming b &&& accepts (.nand s) b=incoming b := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
private theorem hold_check : ∀ b : Bool,
    incoming b &&& accepts .hold b=incoming b := by decide +kernel

variable {x : Row} {j : Int} {b : Bool} {y : Tape} {g : Gate}

theorem turn (h : In x j b) (p : Left x j (g.load y)) :
    Left (run x g.script.length) (j-7) y ∧
      Out (run x g.script.length) (j-7) (g.send b) := by
  have c : incoming b &&& accepts g b=incoming b := by
    cases g
    · exact nand_check _ _
    exact hold_check _
  unfold accepts at c
  unfold Gate.load at p
  obtain ⟨u,v⟩ := p.attach (restrict h c)
  obtain ⟨l,r⟩ := u.execute (by decide : 0<13) v
  have e : g.front.length+g.rear.length=7 := by cases g <;> rfl
  rw [show j-7=j-g.front.length-g.rear.length by omega]
  exact l.attach r

theorem field {s : Fin 8} (p : Left x j ((Gate.nand s).load y)) (i : Nat) (hi : i<3) :
    x (j-3+i)=s.val.testBit i := by
  rw [show j-3+i=j-↑(3-i:Nat) by omega,p]
  match i with
  | 0 | 1 | 2 => rfl
  | _+3 => omega

theorem trigger {a : Bool} (p : Left x j ((Gate.test a).load y)) :
    x (j-3)=a := by
  have e := field p 0 (by decide)
  rw [show j-3+↑(0:Nat)=j-3 by omega] at e
  exact e.trans (by cases a <;> rfl)

/-- The selected raw gate bit is the only variable in the left controller
for a fixed continuation and the two test commands. -/
theorem single (a : Bool) (y : Tape) (i : Nat) (hi : i≠3) :
    (Gate.test a).load y i=(Gate.test false).load y i := by
  match i with
  | 0 | 1 | 2 | 4 | 5 | _+6 => cases a <;> rfl
  | 3 => omega

end Rule30.Reflect
