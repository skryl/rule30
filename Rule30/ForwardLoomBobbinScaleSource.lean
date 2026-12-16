import Rule30.ForwardLoomBobbinScaleProgram
import Rule30.ForwardLoomBobbinSpoolBirth

/-! The controller and all units appear in a single binary X/Y tape.
A generated unit is an actual high command and appends 00110.
There is no assertion here of a physical Rule 30 alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Scale
open HiddenTile.Ivy.Fifo (Word line)
open Action (rep)

def input (a : Tape) (n : Nat) := Spool.input (a++unary n)
def board (t : Plan) (n : Nat) := input (compile t) (size n)
def unitWord := Spool.stream [4]

theorem shape (a : Tape) (n : Nat) :
    input a n=Spool.stream a++(List.replicate n unitWord).flatten++load Spool.endPiece := by
  have f : Spool.stream (unary n)=(List.replicate n unitWord).flatten := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [unary,rep,Spool.join,←unary,ih,List.replicate_succ,List.flatten_cons,unitWord]
  rw [input,Spool.input,load,List.flatMap_append,←Spool.stream,Spool.join,f,
    load,List.append_assoc]

theorem run (a : Tape) (n k : Nat) :
    Spool.tape (input a n) k=turns (start a n) k :=
  Spool.launch _ _

theorem endpoint (t : Plan) (n : Nat) :
    read (board t n) (stamp (board t n) (2+sweeps t n))=eval t n :=
  (run _ _ _).trans (executes _ _)

theorem drops (a : Tape) (n k : Nat) :
    (∃j,line source (input a n) j=[]) ↔ drains (turns (start a n) k) := by
  rw [halt,Depth.drop _ (2+k),←exact]
  exact iff_of_eq (congrArg drains (run a n k))

theorem exhaustion (t : Plan) (n : Nat) :
    (∃j,line source (board t n) j=[]) ↔ drains (eval t n) := by
  rw [board,drops _ _ (sweeps t n),executes]

theorem write {a z : Tape} {n k m : Nat}
    (g : turns (start a n) k=start z (m+1)) :
    Spool.issued (input a n) (stamp (input a n) (2+k)) 4 := by
  apply Spool.write (xs:=z) (ys:=unary m)
  have f := (run a n k).trans g
  unfold Spool.tape at f
  rw [f]
  rfl

theorem issued (a : Tape) (s : State) (m : Nat) :
    let x := input (pop a s) (5*(m+1))
    Spool.issued x (stamp x 37) 4 :=
  by
    have h := write (a:=pop a s) (z:=a) (n:=5*(m+1)) (k:=35) (m:=m) (positive a s (m+1))
    rw [show 2+35=37 by rfl] at h
    exact h

theorem selectedPhase (a : Tape) (s : State) (m : Nat) :
    let x := input (pop a s) (5*m)
    let y := input (pop a s) 2
    phase (stamp x 12)=0 ∧ phase (stamp y 12)=2 := by
  have f (u : Tape) (n : Nat) :
      phase (stamp (input u n) 12)=(turns (start u n) 9).write := by
    rw [←run,Spool.tape,read,scan.write]
    rfl
  dsimp only
  rw [f,f,pop,beginAt,(written ..).large,(written ..).small]
  exact ⟨rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Scale
