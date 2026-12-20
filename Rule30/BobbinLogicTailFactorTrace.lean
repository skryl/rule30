import Rule30.BobbinLogicTailFactorCall

/-! A data-dependent sequence of arithmetic calls on one orbit.
There is one installed program per depth, independent of the input.
A run is asserted only while all its tested residues are 1 or 2. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Factor
open Pressure.Short (digit)
set_option Elab.async false

def compile (d : Code) (tail : Tape) : Nat → Tape
  | 0 => tail
  | k+1 => install d fun _ => compile d tail k

inductive Trace (d : Code) : Nat → Nat → Nat → Prop
  | done (n : Nat) : Trace d 0 n n
  | step {k n m : Nat} (b : Bool) (h : Trace d k (eval (d b) n) m) :
      Trace d (k+1) (5*n+digit b) m

theorem calls {d : Code} {k n m : Nat} (h : Trace d k n m) (tail : Tape) :
    turns (board (compile d tail k) n) (duration d*k)=board tail m := by
  induction h with
  | done n => rfl
  | step b h ih =>
    rw [compile,Nat.mul_succ,Nat.add_comm _ (duration d),turns.add,call]
    exact ih

theorem orbit {d : Code} {k n m : Nat} (h : Trace d k n m) (tail : Tape) :
    let t := tape (compile d tail k) n
    Fifo.read t (stamp t (duration d*k))=board tail m := by
  dsimp only
  rw [Fifo.exact]
  have g (u : Tape) (x : Nat) : scan 0 (tape u x)=board u x := Energy.install _ _
  rw [g,calls h]

def demo : Code
  | false => ⟨⟨1,1,0⟩,1⟩
  | true => ⟨⟨0,1,0⟩,2⟩

theorem route : Trace demo 3 26 23 :=
  .step (n:=5) false (.step (n:=6) false (.step (n:=7) true (.done _)))

theorem exampleOrbit :
    let t := tape (compile demo [4,0,4] 3) 26
    Fifo.read t (stamp t 414)=board [4,0,4] 23 := orbit route _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Factor
