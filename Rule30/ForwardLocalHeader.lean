import Rule30.ForwardLocalPhysical

/-!
Even the fixed-width program register can be acquired by one
adjacent pair. Hold the pair still for d ticks. The left-permutive
rule recovers the successive header bits from these two columns.
All storage and logic here are fixed by the dimensions.
-/
namespace Rule30.ForwardLocal
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardSlice (Device)
open Tally (roll)

def trace (d : Nat) (x : Row) : Fin (d+1) → Bool × Bool := fun t =>
  let i := (d:Int)+↑(roll d 1)
  (run x (roll d 1+t.val) i,run x (roll d 1+t.val) (i+1))

def pad {d : Nat} (f : Fin (d+1) → Bool × Bool) (t : Nat) :=
  if h : t<d+1 then f ⟨t,h⟩ else (false,false)

def recover (f : Nat → Bool × Bool) : Nat → Nat → Bool
  | 0,t => (f t).2
  | 1,t => (f t).1
  | n+2,t => recover f (n+1) (t+1) ^^ (recover f (n+1) t || recover f n t)

def serial (size d : Nat) (x : Row) : Device :=
  ⟨size,List.ofFn fun i : Fin d => recover (pad (trace d x)) (d-i.val) 0⟩

theorem column (d : Nat) (x : Row) (n t : Nat) (h : n+t≤d) :
    recover (pad (trace d x)) n t=
      run x (roll d 1+t) (↑d+↑(roll d 1)+1-↑n) := by
  match n with
  | 0 => simp [recover,pad,trace,show t<d+1 by omega]
  | 1 => simp [recover,pad,trace,show t<d+1 by omega]
  | n+2 =>
    rw [recover,column d x (n+1) (t+1) (by omega),column d x (n+1) t (by omega),
      column d x n t (by omega),←Nat.add_assoc,run,step,localRule]
    let i := (d:Int)+↑(roll d 1)+1
    rw [show i-↑(n+1:Nat)-1=i-↑(n+2:Nat) by omega,
      show i-↑(n+1:Nat)+1=i-↑n by omega]
    simp [i]

theorem table (size d : Nat) (x : Row) :
    serial size d x=ForwardTandem.load size d x := by
  rw [serial,ForwardTandem.load,Tally.stored]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [column _ _ _ _ (by omega),Nat.add_zero,Ruler.frame]
  congr 1
  omega

/-- At the last sample the right cell is on ray one. One more
stationary tick and a single left move get it to ray minus two. -/
theorem timely (d : Nat) : roll d 1+d+2≤budget d 1 := by
  have h := HeadBoundary.capacity (d+2)
  unfold roll budget Tally.period
  omega

end Rule30.ForwardLocal
