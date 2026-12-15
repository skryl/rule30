import Rule30.CompassGrowthCounterRaceStrideCollect

/-!
There are no pauses at either endpoint. The zero instruction
walks the first eleven ticks of the next leg. The first
successful transfer there finishes eleven ticks sooner.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

def first (b : Bool) (i : Nat) := (!b && decide (i=0))
def base (b : Bool) (q : Nat) := if b then 286*q else 1144*q

def west (x : Nat) (b : Bool) (q i n : Nat) : Check :=
  let f := first b i
  let r := March.spent b i+shift f+n
  let a := 2+base b q+r
  ⟨March.testX x+a,a,1144*(q:Int)-2*↑r,f⟩

def east (x q i n : Nat) : Check :=
  let f := decide (i=0)
  let r := 286*i+shift f+n
  let a := 2+858*q+r
  ⟨March.testX x+a,a,4*(r:Int),f⟩

theorem short (f : Bool) : shift f≤11 := by cases f <;> decide

variable {q i : Nat} {b : Bool}

theorem entered (x q : Nat) : transfer x q=west x true q 0 0 := by
  simp [transfer,west,base,first,shift,March.spent,Nat.add_assoc]

theorem positive (b : Bool) (l : 0<q) : 0<March.units b q := by
  cases b <;> dsimp [March.units] <;> omega

theorem met (l : 0<q) (x i : Nat) :
    (west x b q i 0).u=0 ↔ i=March.units b q := by
  by_cases g : i=0 <;> cases b <;> simp [west,first,shift,March.spent,March.units,g] <;> omega

theorem west_step (x : Nat) (b : Bool) (q i n : Nat) :
    (west x b q i n).go (west x b q i (n+1)).fresh .left 1=west x b q i (n+1) := by
  dsimp [west,Check.go,age,carry,travel,speed]
  simp only [Check.mk.injEq,and_true]
  omega

theorem west_last (x : Nat) (b : Bool) (q i : Nat) :
    (west x b q i 2).go (west x b q (i+1) 0).fresh .left (March.cost b-2-shift (first b i))=
      west x b q (i+1) 0 := by
  have h := short (first b i)
  have l : 286≤March.cost b := by cases b <;> decide
  have f : first b (i+1)=false := by simp [first]
  dsimp only [west,Check.go,age,travel]
  simp only [Check.mk.injEq,and_true,carry,speed,f,show shift false=0 by rfl,←March.each]
  omega

theorem west_turn (x : Nat) (b : Bool) (l : 0<q) :
    (west x b q (March.units b q) 0).go (east x (March.units b q) 0 0).fresh .right 11=
      east x (March.units b q) 0 0 := by
  have f : first b (March.units b q)=false := by simp [first,Nat.ne_of_gt (positive b l)]
  dsimp only [west,east,Check.go,age,travel]
  simp only [Check.mk.injEq,and_true,carry,speed,f,March.total,show shift false=0 by rfl,
    show shift (decide True)=11 by rfl]
  cases b <;> dsimp [base,March.units] <;> omega

theorem east_step (x q i n : Nat) :
    (east x q i n).go (east x q i (n+1)).fresh .right 1=east x q i (n+1) := by
  dsimp [east,Check.go,age,carry,travel,speed]
  simp only [Check.mk.injEq,and_true]
  omega

theorem east_last (x q i : Nat) :
    (east x q i 3).go (east x q (i+1) 0).fresh .right (283-shift (decide (i=0)))=
      east x q (i+1) 0 := by
  have h := short (decide (i=0))
  dsimp only [east,Check.go,age,travel]
  simp only [Check.mk.injEq,and_true,carry,speed,decide_eq_false (Nat.succ_ne_zero i),
    show shift false=0 by rfl]
  omega

theorem east_turn (x : Nat) (l : 0<q) :
    (east x q q 0).go (west x false q 0 0).fresh .left 11=west x false q 0 0 := by
  dsimp only [east,west,Check.go,age,travel]
  simp only [Check.mk.injEq,and_true,carry,speed,decide_eq_false (Nat.ne_of_gt l),
    show shift false=0 by rfl,show shift (first false 0)=11 by rfl]
  dsimp [base,March.spent]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
