import Rule30.HiddenFollowTally

/-!
Combining the checked sections into instructions. Two successive
reads include a complementary copy of the current cell. Their
separation encodes that cell as a 34-tick difference.
-/
namespace Rule30.HiddenFollow.Phase.Tally
open Bridge (Arrival)
open Ruler (frame)
open Unary (Op)

def Placed (x : Row) (j : Int) (p : Nat) : List Section → Prop
  | [] => True
  | a::v => a.On x j p ∧ Placed x (j-↑a.size) (p+a.advance) v

def width : List Section → Nat
  | [] => 0
  | a::v => a.size+width v

def shift : List Section → Nat
  | [] => 0
  | a::v => a.advance+shift v

def legal (s : State) : List Section → Bool
  | [] => true
  | a::v => a.legal s && legal (a.dest s) v

def finish (s : State) : List Section → State
  | [] => s
  | a::v => finish (a.dest s) v

def duration (s : State) : List Section → Nat
  | [] => 0
  | a::v => a.cost s+duration (a.dest s) v

def mark (s : State) := Tap.start s+1

variable {x : Row} {j : Int} {p t : Nat} {s : State} {u v : List Section}

theorem Placed.travel (h : Placed x j p (u++v)) (r : Arrival x j p s t)
    (l : legal s u=true) :
    Arrival x (j-↑(width u)) (p+shift u) (finish s u) (t+duration s u) ∧
    Placed x (j-↑(width u)) (p+shift u) v := by
  induction u generalizing j p s t with
  | nil => simpa [width,shift,finish,duration] using And.intro r h
  | cons a u ih =>
    rw [List.cons_append,Placed] at h
    rw [legal,Bool.and_eq_true] at l
    rw [width,shift,finish,duration,show j-↑(a.size+width u)=j-↑a.size-↑(width u) by omega,
      ←Nat.add_assoc,←Nat.add_assoc]
    exact ih h.2 (a.pass h.1 r l.1) l.2

theorem Placed.raw (h : Placed x j p (.sample::v)) (r : Arrival x j p s t) :
    frame x (t+mark s) (j-675)=Tap.value s := by
  rw [Placed] at h
  have w := (h.1.wait r.1).rephase r.2.2
  have z := (Tap.enter r.2.1 w).raw
  rw [←Ruler.add,show j-↑(span true)+519=j-675 by change j-↑(1194:Nat)+519=j-675;omega] at z
  exact z

structure Job where
  count : Bool
  op : Op

def Job.delta (f : Job) (d : Bool) : Int :=
  if f.count then if d then 1 else -1 else 0

def opposite : Op → Op
  | .hold => .invert
  | .invert => .hold
  | .zero => .zero
  | .one => .one

def slot (f : Job) : List Section :=
  [.sample,.sample,.panel (if f.count then .invert else .hold),
   .sample,.sample,.panel (if f.count then opposite f.op else f.op)]

def close : List Section := [.sample,.panel .one]

theorem effect (f : Job) (s : State) : width (slot f)=12354 ∧ shift (slot f)=90 ∧
    legal s (slot f)=true ∧
    Tap.value (finish s (slot f))=f.op.apply (Tap.value s) ∧
    ↑(duration s (slot f)+mark (finish s (slot f)))+34*f.delta (Tap.value s)=
      (↑(mark s):Int)+9260 := by
  obtain ⟨g,w⟩ := f
  cases s <;> cases g <;> cases w <;> decide +kernel

theorem stop (s : State) : width close=4983 ∧ shift close=32 ∧
    legal s close=true ∧ finish s close=State.low ∧ duration s close=mark s+3242 := by
  cases s <;> decide +kernel

end Rule30.HiddenFollow.Phase.Tally
