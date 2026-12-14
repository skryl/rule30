import Rule30.ForwardDelayQueue
import Rule30.ForwardSliceProgram

/-!
The only variable delays at command boundaries are three lengths.
Their multipliers and the coefficients of the wait are selected
from the finite program. The third length is the square of the first.
No function here reads the absolute time or the sensor coordinate.
-/
namespace Rule30.ForwardDelay
open Rotor.Front.Pair.Compass
open Queue (panel data phase skip production limit)
open Pulse (Word)
open CTS (Program)
open ForwardSlice (Device device)

structure Clock where
  index : Nat
  front : Nat
  rear : Nat
  wall : Nat
  deriving DecidableEq, Repr

def Clock.wait (c : Clock) (d : Device) (b : Bool) :=
  46*c.wall + (if b then 6 else 8)*c.front + d.amount (3*c.index) b*c.rear

def Clock.next (c : Clock) (d : Device) (b : Bool) : Clock :=
  ⟨(c.index+1)%d.size,8*c.front,2^(d.room (3*c.index) b)*c.rear,64*c.wall⟩

/-- Specification, used only in proofs. No tape enters the clock. -/
def shape (p : Program) (j : Nat) (w : Word) : Clock :=
  ⟨(phase p j).val,beat p j,beat p (limit j w),beat p j*beat p j⟩

theorem widthOnly (p : Program) (j : Nat) {u v : Word} (h : u.length=v.length) :
    shape p j u=shape p j v := by
  simp [shape,limit,h]

theorem entries (p : Program) (j : Nat) (b : Bool) :
    (device p).amount (3*(phase p j).val) b=Queue.body (production p j b) ∧
    (device p).room (3*(phase p j).val) b=3*(production p j b).length := by
  have e : phase p (3*(phase p j).val)=phase p j := by
    apply Fin.ext
    change 3*(phase p j).val/3%p.size=(phase p j).val
    rw [Nat.mul_div_cancel_left _ (by decide),Nat.mod_eq_of_lt (phase p j).isLt]
  rw [ForwardSlice.instruction,ForwardSlice.room,production,production,e]
  exact ⟨rfl,rfl⟩

theorem scaled (p : Program) (a b : Nat) : beat p (a+b)=2^b*beat p a := by
  rw [beat,beat,Nat.pow_add,←Nat.mul_assoc,Nat.mul_comm _ (2^b)]

theorem grow (p : Program) (j : Nat) (b : Bool) (w : Word) :
    (shape p j (b::w)).next (device p) b=shape p (j+3) (w++production p j b) := by
  have e : limit (j+3) (w++production p j b)=
      limit (j+3) w+3*(production p j b).length := by
    rw [limit,limit,List.length_append];omega
  simp only [Clock.next,shape,(entries p j b).2,Queue.consLimit,e,scaled p (limit _ _),
    nextBeat,show (device p).size=p.size from rfl,Queue.rotation]
  rw [Nat.mul_mul_mul_comm 8 (beat p j) 8]

theorem waitTime (p : Program) (j : Nat) (b : Bool) (w : Word) :
    finish (beat p j)+(shape p j (b::w)).wait (device p) b=
      (panel p).P*Queue.cost p j b w+opening (beat p (j+3)) := by
  let U := beat p j
  have pop : (panel p).P*skip j b=(if b then 1 else 3)*U := by
    cases b
    · rw [skip,if_neg (by decide),Nat.mul_add,←beat,←beat,twiceBeat]
      unfold U
      simp
      omega
    simp [skip,U,beat]
  have app : (panel p).P*(2^(limit (j+3) w)*Queue.body (production p j b))=
      Queue.body (production p j b)*beat p (limit (j+3) w) := by
    rw [beat,←Nat.mul_assoc,Nat.mul_comm _ (Queue.body _)]
  rw [Queue.cost,Nat.mul_add,pop,app,nextBeat,opening,finish,Clock.wait,shape]
  dsimp only
  rw [(entries p j b).1,Queue.consLimit,Nat.mul_mul_mul_comm 8 (beat p j) 8]
  unfold U
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false] <;> omega

end Rule30.ForwardDelay
