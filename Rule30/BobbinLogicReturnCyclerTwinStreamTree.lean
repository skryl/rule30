import Rule30.BobbinLogicReturnCyclerTwinStreamShape

/-! The computed branch bit itself becomes the next input symbol.
All succeeding tests operate on the updated bank, on the same
binary queue. The tree depth is still chosen before the run. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 16000

def execute : {n : Nat} → Tree n → Word → State
  | _, .stop u,v => ⟨0,bank v++u⟩
  | _, .ask a l r,v => execute (if bit a v then r else l) (next a v)
termination_by n => n

def input {n : Nat} (t : Tree n) := build (compile t)
def due (w : Word) (n : Nat) := 5*w.length+73*n

theorem runTree {n : Nat} (t : Tree n) (v : Word) :
    turns ⟨0,render v (compile t)⟩ (73*n)=execute t v := by
  induction n generalizing v with
  | zero =>
    cases t
    rw [execute]
    rfl
  | succ n ih =>
    cases t with
    | ask a l r =>
      rw [compile,show 73*(n+1)=73+73*n by omega,turns.add,chooseNext (shape l r),execute,
        which,←ih (if bit a v then r else l)]
      cases bit a v <;> rfl

theorem continuous {n : Nat} (t : Tree n) (v w : Word) :
    turns (scan 0 (input t v w)) (due w n)=execute t (run v w) := by
  rw [due,input,turns.add,computed,runTree]

theorem readout {n : Nat} (t : Tree n) (v w : Word) (k : Nat) :
    let x := input t v w
    read x (stamp x (due w n+k))=turns (execute t (run v w)) k := by
  dsimp only
  rw [Fifo.exact,turns.add,continuous]

theorem empties {n : Nat} (t : Tree n) (v w : Word) :
    (∃k,line source (input t v w) k=[]) ↔ drains (execute t (run v w)) := by
  rw [Fifo.halt,Depth.drop _ (due w n),continuous]

def cascade (a : Digit) (u : Tape) : (n : Nat) → Tree n
  | 0 => .stop u
  | n+1 => .ask a (cascade a u n) (cascade a u n)

def iterate (a : Digit) : Nat → Word → Word
  | 0,v => v
  | n+1,v => iterate a n (next a v)

theorem repeated (a : Digit) (u : Tape) (n : Nat) (v : Word) :
    execute (cascade a u n) v=⟨0,bank (iterate a n v)++u⟩ := by
  induction n generalizing v with
  | zero => rw [cascade,execute];rfl
  | succ n ih => rw [cascade,execute,ite_self,ih,iterate]

theorem loop (a : Digit) (u : Tape) (n : Nat) (v w : Word) :
    let x := input (cascade a u n) v w
    read x (stamp x (due w n))=⟨0,bank (iterate a n (run v w))++u⟩ := by
  dsimp only
  rw [Fifo.exact,continuous,repeated]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch
