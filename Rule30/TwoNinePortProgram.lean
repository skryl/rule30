import Rule30.TwoNinePortPeriod
import Rule30.TwoNineArithmetic

/-! A pair of trits executing register instructions with a common 559-tick
cadence. Only the literal input sites vary with the starting values. -/
namespace Rule30.Two.Feedback.Nine.Port.Fast
open Recurrent Control Packet Plan.Packed Routing.Op
open Device (Stream)
set_option Elab.async false

abbrev Program := Nat → Pair.Instr

def schedule (p : Program) : Stream where
  op i := (p i).device
  progress i := by rw [Pair.Instr.cost];decide

def eval (p : Program) (x y : Trit) : Nat → Trit × Trit
  | 0 => (x,y)
  | i+1 =>
    let s := eval p x y i
    (p i).step s.1 s.2

def date (i : Nat) := 39+559*i
def site (i : Nat) : Int := -18-258*i
def measure (z : Row) (i : Nat) :=
  let s := unpack (Nine.read (fun j => run z (date i) (j+site i)))
  (low s,high s)

theorem timing (p : Program) (i : Nat) : clock (schedule p) i=3+43*i := by
  have g : (schedule p).clock i=43*i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Device.Stream.clock,ih,Nat.mul_succ]
      exact congrArg (Nat.add (43*i)) (p i).cost
  rw [clock,g]

theorem action (p : Program) (x y : Trit) (i : Nat) :
    (schedule p).state (state x y) i=state (eval p x y i).1 (eval p x y i).2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Device.Stream.state,ih,eval]
    exact (p i).action _ _

theorem read (p : Program) (x y : Trit) (i : Nat) :
    measure (input (schedule p) x y) i=eval p x y i := by
  have h := observe (schedule p) x y i
  rw [timing,action] at h
  have k : date i=13*(3+43*i) := by unfold date;omega
  have v (j : Int) : j+site i=j-6*↑(3+43*i:Nat) := by unfold site;omega
  simp only [measure,k,v,h,recover,low_pair,high_pair]

theorem repeats (p : Program) {n r : Nat} (pos : 0<r)
    (rep : ∀ i,n≤i → p (i+r)=p i) : (schedule p).Repeats n r := by
  refine ⟨pos,?_⟩
  intro i l
  simp only [schedule,rep i l]

theorem finite (p : Program) {n r : Nat} (pos : 0<r)
    (rep : ∀ i,n≤i → p (i+r)=p i) (x y : Trit) (i : Nat) :
    measure ((compile (schedule p) n r).row (pairBits x y)) i=eval p x y i := by
  rw [encoded (repeats p pos rep),read]

end Rule30.Two.Feedback.Nine.Port.Fast
