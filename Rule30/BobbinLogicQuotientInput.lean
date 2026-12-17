import Rule30.BobbinLogicQuotient

/-! One input high per unit. The entry route prints the same cells
as the repeated division route. Outputs differ only in the origin of
the final write phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Quotient
open Action (act below rep)
open Drift (Sends)
set_option Elab.async false

def entry : Tape := [4,4,2,4,4,4,4,4,0]
def single : Tape := [2,2,0,2,2,3]
def start := entry ++ [0]

theorem initial : Sends entry [4] entry single := by
  apply Reel.sound
  decide +kernel

theorem singles (d : Digit) :
    send 0 (rep single d.val)=⟨d,cell.take (5*d.val)⟩ := by
  decide +revert +kernel

theorem complete : send 0 (rep single 5)=⟨0,cell⟩ := by decide +kernel

theorem full (m : Nat) : send 0 (rep single (5*m))=⟨0,register m⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,Action.rep.add,send.append,ih,complete,register,register,Action.rep.back]
    rfl

theorem first (n : Nat) :
    send 0 (rep single n)=⟨phase n, (output n).ones⟩ := by
  have e : rep single n=rep single (5*(n/5))++rep single (phase n).val := by
    rw [←Action.rep.add,show 5*(n/5)+(phase n).val=n by unfold phase;simp;omega]
  rw [e,send.append,full,singles]
  rfl

theorem installed (n : Nat) :
    Sends start (Scale.unary (5*n)) start (register n) :=
  (copies initial _).thenRun (Sends.row (full n))

/-- After the initial conversion the original count is represented
once, in the very same format that every later quotient uses. -/
theorem reduced (k n : Nat) :
    Sends (start ++ clock k) (Scale.unary (5^(k+1)*n)) (start ++ clock k)
      (register n) := by
  rw [Nat.pow_succ',Nat.mul_assoc]
  exact (installed _).thenRun (repeatStep k n)

def stem : Nat → Tape
  | 0 => entry
  | k+1 => start ++ clock k ++ route

def origin : Nat → Digit
  | 0 => 0
  | _+1 => 4

def armed : Nat → Tape
  | 0 => single
  | _+1 => ready

def select (k n : Nat) := origin k + phase n

theorem before (k n : Nat) :
    Sends (stem k) (Scale.unary (5^k*n)) (stem k) (rep (armed k) n) := by
  cases k with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    exact copies initial _
  | succ k => exact (reduced k n).thenRun (copies prepare _)

theorem use (k n : Nat) :
    send (origin k) (rep (armed k) n)=⟨select k n,(output n).ones⟩ := by
  cases k with
  | zero =>
    rw [select,origin,armed,show ∀d : Digit,0+d=d by decide]
    exact first _
  | succ k => exact divide _

theorem length_stem (k : Nat) : (stem k).length=9*k+9 := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [stem,List.length_append,List.length_append,length_clock,
      show route.length=8 by rfl,show start.length=10 by rfl,Nat.mul_succ]
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Quotient
