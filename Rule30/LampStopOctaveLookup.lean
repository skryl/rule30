import Rule30.HiddenFollowWanderStation

/-!
Signed lookup by unmodified Rule 30 travel. All elementary cycles have
the same width. A counted one changes the travel time by 34 ticks per
cycle, with sign set by a live bit. In 91 cycles the difference is
3094 ticks, exactly one ordinary table entry's net displacement.
-/
namespace Rule30.LampStop.Octave.Lookup
open HiddenFollow.Phase
open Wander (Cmd space time value)

structure Flight (d : Bool) (v : List Cmd) (delta : Int) (b : Bool) : Prop where
  distance : ↑(space v) - ↑(time d v) = delta
  result : value d v = b

variable {b d e : Bool} {p q : Int} {v w : List Cmd}

theorem Flight.empty (d : Bool) : Flight d [] 0 d := ⟨rfl,rfl⟩

theorem Flight.next (h : Flight d v p b) (k : Flight b w q e) :
    Flight d (v++w) (p+q) e := by
  obtain ⟨a,_,c,t,_⟩ := Wander.algebra d v w
  refine ⟨?_,by rw [c,h.result,k.result]⟩
  rw [a,t,h.result,←h.distance,←k.distance]
  omega

theorem Flight.move (h : Flight d v p b) (l : p=q) : Flight d v q b := l ▸ h

def repeatBlock (v : List Cmd) : Nat → List Cmd
  | 0 => []
  | n+1 => v++repeatBlock v n

theorem Flight.repeat (h : Flight d v p d) (n : Nat) :
    Flight d (repeatBlock v n) (↑n*p) d := by
  induction n with
  | zero => simpa [repeatBlock] using Flight.empty d
  | succ n ih =>
    exact (h.next ih).move (by rw [Int.natCast_succ,Int.add_mul,Int.one_mul];omega)

def gate (b : Bool) : List Cmd := [.bare,.bare,.op (if b then .one else .zero),.op .hold]
def cycle (b : Bool) : List Cmd :=
  let a : Unary.Op := if b then .invert else .hold
  [.bare,.op a,.bare,.op a]

theorem gate_flight (d b : Bool) : Flight d (gate b) 3094 b := by
  cases d <;> cases b <;> exact ⟨rfl,rfl⟩

def index (d : Bool) (y : List Bool) : Nat :=
  if d then y.length-y.count true else y.length+y.count true

def stride (d b : Bool) : Nat := if b then (if d then 0 else 2) else 1

theorem index_cons (d b : Bool) (y : List Bool) :
    index d (b::y)=stride d b+index d y := by
  have e := List.count_le_length (a:=true) (l:=y)
  cases d <;> cases b <;> simp [index,stride,List.count_cons] <;> omega

theorem bound (d : Bool) (y : List Bool) : index d y≤2*y.length := by
  have e := List.count_le_length (a:=true) (l:=y)
  unfold index
  split <;> omega

def weight (k : Nat) (b : Bool) := repeatBlock (cycle b) (k*91)
def weights (k : Nat) : List Bool → List Cmd
  | [] => []
  | b::y => weight k b++weights k y

theorem cycle_flight (d b : Bool) :
    Flight d (cycle b) (34*(92-↑(stride d b))) d := by
  cases d <;> cases b <;> exact ⟨rfl,rfl⟩

theorem weight_flight (d b : Bool) (k : Nat) :
    Flight d (weight k b) (↑k*(3094*(92-↑(stride d b)))) d := by
  apply ((cycle_flight d b).repeat (k*91)).move
  rw [Int.natCast_mul,Int.mul_assoc,←Int.mul_assoc (↑(91:Nat)) 34]
  rfl

theorem weights_flight (d : Bool) (k : Nat) (y : List Bool) :
    Flight d (weights k y) (↑k*(3094*(92*↑y.length-↑(index d y)))) d := by
  induction y with
  | nil => simpa [weights,index] using Flight.empty d
  | cons b y ih =>
    apply ((weight_flight d b k).next ih).move
    rw [←Int.mul_add,←Int.mul_add 3094,List.length_cons,index_cons]
    congr 2
    omega

end Rule30.LampStop.Octave.Lookup
