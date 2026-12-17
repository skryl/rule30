import Rule30.BobbinLogicReel

/-! A unary register whose five-to-one division restores its own code.
The first eight sweeps act separately on every copy. Sweep nine
writes five new highs per copy and advances the cursor by one. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quotient
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

def cell : Tape := [1,1,0,1,1, 2,2,1,2,2, 3,3,2,3,3, 4,4,3,4,4, 0,0,4,0,0]
def ready : Tape := [1,1,2,3,2,2]
def route : Tape := [4,1,1,0,0,1,1,2]
def cycle := route ++ [4]
def register (n : Nat) := rep cell n

def output (n : Nat) : State :=
  ⟨4 + phase n, register (n/5) ++ cell.take (5*(n%5))⟩

theorem prepare : Sends route cell route ready := by
  apply Reel.sound
  decide +kernel

theorem copies {s u v : Tape} (h : Sends s u s v) (n : Nat) :
    Sends s (rep u n) s (rep v n) := by
  induction n with
  | zero => exact Sends.empty _
  | succ n ih => exact h.join ih

theorem five : send 4 (rep ready 5)=⟨4,cell⟩ := by decide +kernel

theorem partialRun (d : Digit) :
    send 4 (rep ready d.val)=⟨4+d,cell.take (5*d.val)⟩ := by
  decide +revert +kernel

theorem groups (m : Nat) : send 4 (rep ready (5*m))=⟨4,register m⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,Action.rep.add,send.append,ih,five,register,register,Action.rep.back]
    rfl

/-- The resulting cursor and the entire ordered queue are determined
by different parts of the count, with a short remainder at the rear. -/
theorem divide (n : Nat) : send 4 (rep ready n)=output n := by
  have e : rep ready n=rep ready (5*(n/5))++rep ready (phase n).val := by
    rw [←Action.rep.add,show 5*(n/5)+(phase n).val=n by unfold phase;simp;omega]
  rw [e,send.append,groups,partialRun]
  rfl

theorem block : Sends cycle (register 5) cycle cell := by
  exact (copies prepare 5).thenRun (Sends.row five)

theorem step (n : Nat) : Sends cycle (register (5*n)) cycle (register n) := by
  rw [register,Action.rep.mul]
  exact copies block n

def clock (k : Nat) := rep cycle k

/-- No new representation of the operand or extra input copy is needed
between divisions. The phases are prescribed at this interface. -/
theorem repeatStep (k n : Nat) :
    Sends (clock k) (register (5^k*n)) (clock k) (register n) := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact (step _).thenRun ih

theorem length_register (n : Nat) : (register n).length=25*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [register,rep,List.length_append,←register,ih,Nat.mul_succ]
    exact Nat.add_comm _ _

theorem length_clock (k : Nat) : (clock k).length=9*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [clock,rep,List.length_append,←clock,ih,Nat.mul_succ]
    exact Nat.add_comm _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Quotient
