import Rule30.ForwardLoomBobbinSpoolStages
import Rule30.ForwardLoomBobbinExact

/-! Five-phase unary arithmetic. A route lists the phases that an operand
receives at successive sweeps. The equalities checked here cover one
unit for each multiplication and five units for the division. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Scale
open Action (act below rep)

def unary (n : Nat) : Tape := rep [4] n

inductive Op where
  | twice | thrice | push | pop
deriving DecidableEq, Repr

def route : Op → Tape
  | .twice => [2,2,4,4,4,4,1,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4]
  | .thrice => [3,2,4,4,4,4,4,2,4,4,4,1,0,4,4,1,3,4,4,1,0,2,3,4,4,4,4,4,4,4,3,1,4,3,0,2,2,4]
  | .push => [3,4,4,4,4,4,4,4,3,4,3,4,4,4,2,3,0,2,2,2,4,2,3,4,4,4,4,4,4,4,4,4,4,4,1,4]
  | .pop => [3,2,4,4,4,4,4,0,0,4,1,4,0,0,1,2,2,4,1,1,4,4,1,3,4,4,4,4,4,4,4,4,3,3,4]

def denom : Op → Nat
  | .pop => 5
  | _ => 1

def factor : Op → Nat
  | .twice => 2
  | .thrice => 3
  | .push => 5
  | .pop => 1

def pass : Tape → Tape → Tape → Bool
  | [],u,v => u==v
  | p::s,u,v =>
    let a := Exact.sendFast p u
    a.write==p && pass s a.ones v

theorem pass.sound (s u v : Tape) (e : pass s u v=true) :
    act u s=s ∧ below u s=v := by
  induction s generalizing u with
  | nil =>
    rw [pass,beq_iff_eq] at e
    exact ⟨rfl,e⟩
  | cons p s ih =>
    rw [pass,Exact.sendFast.eq,Bool.and_eq_true,beq_iff_eq] at e
    rw [act,below,e.1,(ih _ e.2).1,(ih _ e.2).2]
    exact ⟨rfl,rfl⟩

theorem unit (op : Op) :
    act (unary (denom op)) (route op)=route op ∧
    below (unary (denom op)) (route op)=unary (factor op) := by
  apply pass.sound
  cases op <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Scale
