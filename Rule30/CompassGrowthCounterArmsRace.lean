import Rule30.CompassGrowthCounterArmsInput

/-!
The two paths use opposite instruction orders. The last test of
the selected path determines which register is tested first on
the next round. Both labels recur on arbitrarily long executions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms.Race
open Stop (detector)

def program : Program 1 := fun b q =>
  if b=decide (q.val=0) then ⟨.decY,false,true⟩ else ⟨.decX,false,true⟩

theorem valid : Valid program := by
  exact ⟨rfl,by decide,rfl⟩

abbrev wins := Halts (Two.step (machine program)) (Two.stopped (machine program))
def here (q : Phase 1) (b : Bool) (x y : Nat) : State 1 := ⟨some (q,b),x,y⟩

theorem move (q : Phase 1) (b : Bool) (x y : Nat) :
    wins (here q b x y) ↔ wins (Two.step (machine program) (here q b x y)) := by
  constructor
  · rintro ⟨_|n,h⟩
    · exact False.elim (by cases (stopped program _).mp h)
    exact ⟨n,h⟩
  rintro ⟨n,h⟩
  exact ⟨n+1,h⟩

theorem loop (y : Nat) : ¬wins (here 0 true 0 y) := by
  rintro ⟨n,h⟩
  induction n using Nat.strongRecOn generalizing y with
  | ind n ih =>
    match n with
    | 0 => cases (stopped program _).mp h
    | 1 => cases y <;> cases (stopped program _).mp h
    | n+2 =>
      cases y with
      | zero => exact ih n (by omega) 0 h
      | succ y => exact ih n (by omega) y h

theorem zero (b : Bool) (y : Nat) : wins (here 0 b 0 y) ↔ b=false := by
  cases b
  · exact iff_of_true ⟨1,rfl⟩ rfl
  exact iff_of_false (loop y) (by decide)

theorem toggle (b : Bool) (x : Nat) :
    wins (here 0 b (x+1) 0) ↔ wins (here 0 (!b) x 0) := by
  rw [move]
  cases b
  · exact move 1 false x 0
  exact move 1 true (x+1) 0

theorem wash (b : Bool) (x y : Nat) :
    wins (here 0 b (x+1) (y+1)) ↔ wins (here 0 false x y) := by
  rw [move]
  cases b
  · exact move 1 false x (y+1)
  exact move 1 true (x+1) y

theorem parity (b : Bool) (x : Nat) :
    wins (here 0 b x 0) ↔ b=decide (x%2=1) := by
  induction x generalizing b with
  | zero => exact zero b 0
  | succ x ih =>
    rw [toggle,ih]
    cases b <;> simp <;> omega

theorem difference (b : Bool) (x y : Nat) :
    wins (here 0 b (x+1) (y+1)) ↔ (x-y)%2=0 := by
  induction x generalizing b y with
  | zero => rw [wash,zero];simp
  | succ x ih =>
    cases y with
    | zero => rw [wash,parity];simp;omega
    | succ y => rw [wash,ih];simp

theorem alarm (b : Bool) (x y : Nat) :
    detector.eventually (code.row (input program ⟨x,y⟩ b)) ↔
      if x=0 then b=false else if y=0 then b=decide (x%2=1) else (x-y)%2=0 := by
  rw [←correct _ _ _ valid]
  cases x with
  | zero => exact zero b y
  | succ x =>
    cases y with
    | zero => exact parity b (x+1)
    | succ y => simpa using difference b x y

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Arms.Race
