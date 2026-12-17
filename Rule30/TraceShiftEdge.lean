import Rule30.TraceShiftCapacity
import Rule30.Counter

/-!
For a row with a leftmost one at the origin, a receiver on two
right-moving rays first touches the expanding front at tick k.
The same two rays receive arbitrarily many successive clock bits,
each physically written into one of the next two lower rays.
-/
namespace Rule30.TraceShift.Edge
open Ruler (frame)
open Carrier (ray)
open Clock (Root Tap)
open Quad.Glider.Courier (tick)

def lane (k : Nat) : Int := -2*↑k
def age (j : Nat) := j/2
def side (j : Nat) : Int := ↑(j%2)
def address (k j : Nat) := lane k+side j
def arrival (k j : Nat) := k+age j

def input (x : Row) (k j : Nat) := frame x (arrival k j) (address k j)
def target (x : Row) (k j : Nat) := frame x (arrival k j) (address k j-2)
def output (x : Row) (k j : Nat) := frame x (arrival k j+1) (address k j-2)

theorem pair (k j : Nat) : address k j=lane k ∨ address k j=lane k+1 := by
  unfold address side;omega

theorem coordinate (x : Row) (t : Nat) (i : Int) :
    frame x t i=ray x t (i+2*↑t) := by
  rw [frame,ray,show i+2*↑t-↑t=i+↑t by omega]

theorem first (x : Row) (h : Root x) (k : Nat) :
    (∀ t<k, ∀ r≤lane k+1, frame x t r=false) ∧ frame x k (lane k)=true := by
  unfold lane
  constructor
  · intro t ht r l
    rw [coordinate];exact (h.after t).blank _ (by omega)
  rw [coordinate,show -2*↑k+2*↑k=(0:Int) by omega];exact (h.after k).high

theorem position (k j : Nat) : address k j+2*↑(arrival k j)=(j:Int) := by
  unfold address lane side arrival age;omega

theorem read (x : Row) (k j : Nat) : input x k j=ray x (arrival k j) j := by
  rw [input,coordinate,position]

theorem written (x : Row) (k j : Nat) :
    output x k j=ray x (arrival k j+1) j := by
  have := position k j
  rw [output,coordinate,show address k j-2+2*↑(arrival k j+1:Nat)=(j:Int) by omega]

variable {x : Row} {j k p : Nat}

theorem guard (h : Tap x p j) (l : (j-1)*p≤arrival k j) :
    frame x (arrival k j) (address k j-1)=false := by
  rw [coordinate,show address k j-1+2*↑(arrival k j)=(j:Int)-1 by
    have := position k j;omega]
  exact h.guard l

theorem gate (x : Row) (a : Int) (u : x (a-1)=false) :
    frame x 1 (a-2)=(x (a-2) ^^ x a) := by
  rw [tick,show a-2+1=a-1 by omega,show a-2+2=a by omega,u,localRule,Bool.false_or]

theorem transfer (h : Tap x p j) (l : (j-1)*p≤arrival k j) :
    output x k j=(target x k j ^^ input x k j) := by
  rw [output,Ruler.add]
  exact gate _ _ (guard h l)

end Rule30.TraceShift.Edge
