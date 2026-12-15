import Rule30.TwoExpandRoad

/-!
All three paths move west by 78 sites per block. Their times are
624, 273 and 390 ticks. The first block also absorbs the physical
turn of 8 sites in 20 ticks.
-/
namespace Rule30.Two.Expand.Road
open Motion ReturnMemory Reflect
open Echo (Speed)
variable {x : Row} {j : Int} {b : Bool} {y : Tape} {k n : Nat}

def period : Speed → Nat
  | .slow => 624
  | .fast => 273
  | .middle => 390

def lane : Speed → Path
  | .slow => path 0 2 42 15 0
  | .fast => path 2 1 9 0 7
  | .middle => path 1 1 18 0 11

def start : Speed → Path
  | .slow => path 2 2 38 0 8
  | .fast => path 1 2 11 6 0
  | .middle => path 4 2 20 0 0

theorem block (v : Speed) (b : Bool) :
    time (lane v)=period v ∧ delta (lane v)= -78 ∧ act (lane v) b=b ∧
    20+time (start v)=period v ∧ delta (start v)= -70 ∧ act (start v) b=b := by
  cases v <;> cases b <;> decide +kernel

def repeatTape (v : Speed) : Nat → Tape → Tape
  | 0,y => y
  | n+1,y => load (lane v) (repeatTape v n y)

theorem more {v : Speed} (e : Live x j b (repeatTape v (n+1) y)) :
    Live (Rule30.run x (period v)) (j-78) b (repeatTape v n y) := by
  have r := execute (p:=lane v) (y:=repeatTape v n y) e
  obtain ⟨t,s,u,_⟩ := block v b
  rwa [t,s,u,show j+ -78=j-78 by omega] at r

theorem move {v : Speed} (e : Live x j b (repeatTape v n y)) :
    Live (Rule30.run x (period v*n)) (j-78*n) b y := by
  induction n generalizing x j with
  | zero => simpa [Rule30.run,repeatTape] using e
  | succ n ih =>
    rw [show period v*(n+1)=period v+period v*n by rw [Nat.mul_succ,Nat.add_comm],
      run_add,show j-78*↑(n+1:Nat)=j-78-78*n by omega]
    exact ih (more e)

theorem sample {v : Speed} (e : Live x j b (repeatTape v n y)) (i : Nat) (l : i≤n) :
    Rule30.run x (period v*i) (j-78*i+1)=b := by
  induction i generalizing n j x with
  | zero => simpa [Rule30.run] using e.read
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [show period v*(i+1)=period v+period v*i by rw [Nat.mul_succ,Nat.add_comm],
        run_add,show j-78*↑(i+1:Nat)+1=j-78-78*i+1 by omega]
      exact ih (more e) (by omega)

end Rule30.Two.Expand.Road
