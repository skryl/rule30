import Rule30.CompassGrowthCounterRaceScale

/-!
An entry interface for composition on the same row. Parameter s
counts physical pairs per successful loop, u the pairs of lead time
and w the total of the future X refills. A finite list enumerates
the actual instruction labels.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Stop (detector)

structure Device (s u w : Nat) where
  Q : Type
  table : Q → Two.Instr Q
  labels : List Q
  all : ∀ q,q∈labels
  startLabel : Q
  stopLabel : Q
  simulation : Two.Realizes table detector
  beginAt : ∀ a b i x y : Nat,a=i+u+s*(x+w) → b=i+u+s*y →
    simulation.Rel ⟨startLabel,x,y⟩ (run (seed a b) (286*i))
  terminal : ∀ (x : Nat) (z : Row),detector.fires z → simulation.Rel ⟨stopLabel,x,0⟩ z
  done : table stopLabel=.halt

def labels : List Label :=
  [.testY,.testX,.refund,.stop]++
    [false,true].flatMap fun b => [false,true].flatMap fun c =>
      [Beacon.Pay.test,.one,.two,.three].map fun p => .grow ⟨b,c,p⟩

theorem count : labels.length=20 := rfl

theorem covers (q : Label) : q∈labels := by
  cases q with
  | grow g =>
    rcases g with ⟨b,c,p⟩
    cases b <;> cases c <;> cases p <;> decide
  | _ => decide

def bottom {s : Nat} (p : 0<s) : Device s 0 0 where
  Q := Label
  table := program
  labels := labels
  all := covers
  startLabel := .testY
  stopLabel := .stop
  simulation := Scale.simulation p
  beginAt := by
    intro a b i x y l m
    exact Scale.Rel.first _ _ _ _ _ l m
  terminal := Scale.Rel.terminal
  done := rfl

namespace Layer
def fee (n : Nat) := n/286+1

inductive PC (Q : Type) (n : Nat) where
  | testX | testY
  | add (j : Fin n)
  | next (q : Q)

variable {s u w : Nat} (d : Device s u w) (n : Nat)

def move : Two.Instr d.Q → Two.Instr (PC d.Q n)
  | .incX q => .incX (.next q)
  | .incY q => .incY (.next q)
  | .decX k z => .decX (.next k) (.next z)
  | .decY k z => .decY (.next k) (.next z)
  | .halt => .halt

def select (m : Nat) : PC d.Q n :=
  if h : m<n then .add ⟨m,h⟩ else .next d.startLabel

def table : PC d.Q n → Two.Instr (PC d.Q n)
  | .testX => .decX .testY (select d n 0)
  | .testY => .decY .testX (.next d.stopLabel)
  | .add j => .incX (select d n (j.val+1))
  | .next q => move d n (d.table q)

def inventory : List (PC d.Q n) :=
  [.testX,.testY]++List.ofFn PC.add++d.labels.map PC.next

theorem size : (inventory d n).length=n+2+d.labels.length := by
  simp only [inventory,List.length_append,List.length_ofFn,List.length_map,List.length_cons,
    List.length_nil]
  omega

theorem listed (q : PC d.Q n) : q∈inventory d n := by
  cases q with
  | testX | testY => simp [inventory]
  | next q => simp [inventory,d.all]
  | add j =>
    have a : (PC.add j : PC d.Q n) ∈ List.ofFn PC.add := List.mem_ofFn.mpr ⟨j,rfl⟩
    simp [inventory,a]

abbrev State := Two.Config (PC d.Q n)
def lift (c : Two.Config d.Q) : State d n := ⟨.next c.pc,c.x,c.y⟩
def first (x y : Nat) : State d n := ⟨.testX,x,y⟩
def second (x y : Nat) : State d n := ⟨.testY,x,y⟩
def filling (m y : Nat) : State d n := ⟨select d n m,m,y⟩

theorem forward (c : Two.Config d.Q) :
    Two.step (table d n) (lift d n c)=lift d n (Two.step d.table c) := by
  simp only [Two.step,lift,table]
  cases d.table c.pc <;> simp only [move] <;> try split <;> rfl

theorem ending (c : Two.Config d.Q) :
    Two.stopped (table d n) (lift d n c) ↔ Two.stopped d.table c := by
  simp only [Two.stopped,lift,table]
  cases d.table c.pc <;> simp [move]

theorem up {m : Nat} (h : m<n) (y : Nat) :
    Two.step (table d n) (filling d n m y)=filling d n (m+1) y := by
  simp only [Two.step,filling,select,dif_pos h,table]

end Layer
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
