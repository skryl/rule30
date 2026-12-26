import Rule30.BobbinLogicTailTrioDispatch
import Rule30.BobbinLogicTailTrioEnd

/-! All-time source exhaustion after a command selected by a remembered
bit. The final test is independent of the bit and reads the computed
operand alone. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def stop : Branch.Code := fun _ => none
def report (i : Site) := Branch.answer (decide (i=1))
def check := Branch.install stop report

theorem after (b : Bool) (k : Nat) :
    turns (board check (out b (5*k))) (Branch.duration stop) =
      board (Branch.answer b) 0 := by
  cases b
  · rw [show out false (5*k)=5*(36*k+2)+digit 0 by change 36*(5*k)+13=5*(36*k+2)+3;omega]
    exact Branch.run (Branch.prepared stop report) 0 _
  · rw [show out true (5*k)=5*(54*k+4)+digit 1 by change 54*(5*k)+21=5*(54*k+4)+1;omega]
    exact Branch.run (Branch.prepared stop report) 1 _

def control (v : Tape) :=
  next decision (fun _ => 1) (fun _ => later 1 v)

theorem computed (b : Bool) (k : Nat) (v : Tape) :
    let s := launch (control v) (initial b (5*k+1))
    read s (stamp s 300)=board v (out b k) := by
  have h : Steps (decision b) 0 (18*(5*k+1)+15) [false] (out b k) := by
    rw [show 18*(5*k+1)+15=5*(18*k+6)+3 by omega]
    cases b
    · rw [show out false k=2*(18*k+6)+1 by change 36*k+13=_;omega]
      exact .step (x:=18*k+6) (b:=false) .done
    · rw [show out true k=3*(18*k+6)+3 by change 54*k+21=_;omega]
      exact .step (x:=18*k+6) (b:=false) .done
  exact resume decision (fun _ => 1) (fun _ => later 1 v) b (5*k+1) h rfl
    (deliver 1 v [false] rfl)

/-- One complete five-rule binary queue. It drains on the triple
path and stays live forever on the double path. -/
theorem drains (b : Bool) (k : Nat) :
    (∃t, line Bobbin.source (launch (control check) (initial b (5*(5*k)+1))) t=[]) ↔
      b=true := by
  have h := computed b (5*k) check
  dsimp only at h
  rw [Fifo.exact,launch] at h
  have a (z : Tape) (m : Nat) : scan 0 (Trio.tape z m)=board z m := Energy.install _ _
  rw [a] at h
  apply Branch.iff_answer
  exact ⟨300+Branch.duration stop,by rw [turns.add,h,after]⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch
