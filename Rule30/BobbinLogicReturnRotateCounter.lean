import Rule30.BobbinLogicReturnRotateBoard

/-! Store zero as one copy, and push one digit 2 per increment.
Every call with live output exchanges the roles of the counters.
A pop acts on the first counter, a push on the second. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
open Tail (Program)
open Pressure.Short (digit)
set_option Elab.async false
set_option maxRecDepth 16000

def count : Nat → Nat
  | 0 => 1
  | n+1 => 5*count n+2

def test : Nat → Bool
  | 0 => false
  | _+1 => true

def rest : Nat → Nat
  | 0 => 0
  | n+1 => count n

theorem readout (n : Nat) : count n=5*rest n+digit (test n) := by cases n <;> rfl

def loaded (c : Program) (x y : Nat) := board c (count x) (count y)
def blank : Program := ⟨[],[]⟩
def live : Program := ⟨[],[3,3,0]⟩

theorem present (c : Program) (x y : Nat) : (loaded c x y).ones≠[] := by
  rw [loaded,readout x]
  exact alive c (test x) (rest x) (count y)

def keep : Op := some ⟨⟨0,0,0⟩,0⟩
def one : Op := some ⟨⟨0,0,0⟩,1⟩
def more : Op := some ⟨⟨0,0,1⟩,2⟩

inductive Kind where
  | pop | push | swap | erase
  deriving DecidableEq, Repr

def code : Kind → Code
  | .pop,b => ⟨if b then keep else one, keep⟩
  | .push,b => ⟨if b then more else one, more⟩
  | .swap,b => ⟨if b then more else one, keep⟩
  | .erase,_ => ⟨none,none⟩

theorem costs : duration (code .pop)=55 ∧ duration (code .push)=90 ∧
    duration (code .swap)=90 ∧ duration (code .erase)=94 := by decide +kernel

def output (k : Kind) (v : Program) (x y : Nat) : State :=
  match k with
  | .pop => loaded v y (x-1)
  | .push => loaded v (y+1) x
  | .swap => loaded v y x
  | .erase => board v 0 0

theorem run {c v : Program} {k : Kind} (x y : Nat)
    (h : Works (code k) c (test x) v) :
    Later (loaded c x y) (output k v x y) := by
  have e := call h (rest x) (count y)
  rw [←readout] at e
  cases k <;> cases x <;>
    simpa only [output,loaded,count,rest,test,code,keep,one,more,Tail.Trio.Branch.eval,
      Tail.Factor.eval,Tail.Factor.value,if_true,if_false,Bool.false_eq_true,
      Nat.pow_zero,Nat.pow_one,Nat.mul_one,Nat.one_mul,Nat.add_zero,Nat.succ_sub_one,
      Nat.zero_sub] using e

theorem erase {c v : Program} (x y : Nat)
    (h : ∀b, Works (code .erase) c b v) :
    Later (loaded c x y) (board v 0 0) :=
  run (k:=.erase) x y (h _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
