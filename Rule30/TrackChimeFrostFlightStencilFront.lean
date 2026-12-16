import Rule30.TrackChimeFrostFlightStencilResult

/-! A high crosses a preceding run of zeros at speed one west
in the lab. In the frame of the selected ray its leading edge
moves two sites per tick, even with arbitrary bits behind it. -/
namespace Rule30.TrackChime.Frost.Flight.Stencil
open HiddenTile.Ivy.Fifo (Word)
open Online (At)
set_option Elab.async false
set_option maxHeartbeats 500000

def ray (x : Row) (a : Int) (n k : Nat) :=
  Ruler.frame x n (a+1+↑k)

def leads (x : Row) (a : Int) (n m : Nat) :=
  ray x a n m=true ∧ ∀j,j<m → ray x a n j=false

def burst (x : Row) (a : Int) (n : Nat) :=
  ray x a n 0 || ray x a n 1

theorem rise (x : Row) (a : Int) (n k : Nat) :
    ray x a (n+1) k=(ray x a n k ^^ (ray x a n (k+1) || ray x a n (k+2))) := by
  simp only [ray,Ruler.frame,run,Rule30.step,localRule]
  congr 2 <;> congr 1 <;> omega

variable {x : Row} {a : Int} {n m : Nat}

theorem front (e : leads x a n m) (t k : Nat) (l : k+2*t≤m) :
    ray x a (n+t) k=decide (k+2*t=m) := by
  induction t generalizing k with
  | zero =>
    by_cases h : k=m
    · subst k;simp [e.1]
    simp [e.2 k (by omega),h]
  | succ t ih =>
    rw [←Nat.add_assoc,rise,ih _ (by omega),ih _ (by omega),ih _ (by omega),
      decide_eq_false (by omega : k+2*t≠m),
      decide_eq_false (by omega : k+1+2*t≠m),Bool.false_or,Bool.false_xor,
      show k+2+2*t=k+2*(t+1) by omega]

theorem hit (e : leads x a n m) :
    burst x a (n+m/2)=true ∧ ∀t,t<m/2 → burst x a (n+t)=false := by
  constructor
  · rw [burst,Bool.or_eq_true]
    by_cases p : m%2=0
    · left;rw [front e _ _ (by omega)];simp;omega
    right;rw [front e _ _ (by omega)];simp;omega
  intro t h
  rw [burst,front e _ _ (by omega),front e _ _ (by omega),
    decide_eq_false (by omega : 0+2*t≠m),decide_eq_false (by omega : 1+2*t≠m)]
  rfl

theorem sampled (i t : Nat) :
    burst spark (offset i) t=changeAt (trace i) t := by
  have z : trace i (t+1)=(trace i t ^^ burst spark (offset i) t) := by
    unfold trace Ruler.frame burst ray Ruler.frame
    rw [run,Rule30.step,localRule]
    congr 2 <;> congr 1 <;> omega
  rw [changeAt,z]
  cases trace i t <;> cases burst spark (offset i) t <;> rfl

end Rule30.TrackChime.Frost.Flight.Stencil
