import Rule30.ForwardLoomGridFactor

/-! Date at the contact. Its initial age is set by the middle
operand and the raw tape. Its duration depends only on the outer
operand. On mismatches, the first differing binary position is
strictly below the launch rank. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (state elapsed reaches)
open Spark.Source (program)

def age (n i : Nat) := launch (3*index n i) []-diag n i
def duration (n i : Nat) := adjust n i*age n i
def date (n i j : Nat) := adjust n j*start n i j+duration n i
def order (n i j : Nat) := min (gap n i j) (gap n j j)
def rank (n i : Nat) := Spark.rank (index n i)
def loss (n i j : Nat) := rank n i-order n i j-4

variable (n : Nat) {i j : Nat}

theorem terminal (h : i≤n) : (state program (matched n i) (index n i)).tape=[] :=
  (first n h).1

theorem ageEq (h : i≤n) : age n i=elapsed program (matched n i) (index n i) := by
  rw [elapsed,terminal n h];rfl

theorem arrival (h : i≤n) : diag n i+age n i=2^(3*index n i) := by
  have z := (reaches (earlier n h h)).2
  change diag n i+elapsed program (matched n i) (index n i)=
    launch (3*index n i) (state program (matched n i) (index n i)).tape at z
  rw [terminal n h,Rotor.Front.Pair.Compass.Queue.vacant,←ageEq n h] at z
  exact z

theorem joint (h : i≤n) : date n i i=adjust n i*2^(3*index n i) := by
  rw [date,duration,←Nat.mul_add,←arrival n h];rfl

theorem small (h : i≤n) (l : j≤n) : order n i j+4≤3*index n i := by
  have := narrow n h l;unfold order;omega

theorem off (i j : Nat) : order n i j%3=1 := by
  unfold order gap;omega

theorem delta (h : i≤n) (l : j≤n) (a : j≠i) :
    Difference (order n i j) (date n i j) (date n i i) := by
  have u := (cut n h l).mul (oddAdjust n l)
  have b : refStart n i%2=1 := Rotor.Front.Pair.Compass.Queue.Fast.digit 0 _
  have v := (adjustment n l).mul b
  rw [Nat.mul_comm (refStart n i),Nat.mul_comm (refStart n i),←reference n h] at v
  exact (u.chain v (split n h l a)).add (duration n i)

theorem physical (h : i≤n) (l : j≤n) (a : j≠i) :
    ∃u,date n i j=2^(order n i j)*u ∧ u%2=1 := by
  apply (delta n h l a).odd
  rw [joint n h]
  exact Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (have := small n h l;by omega)) _

theorem lower (h : i≤n) (b : j<i) :
    loss n i j+12*scale j+39=1248*scale n+60*scale i := by
  have l : j≤n := by omega
  have := small n h l
  have := gaps n h j;have := gaps n l j
  have := jump b;have := pos n
  unfold loss rank Spark.rank index order at *
  omega

theorem upper (l : j≤n) (b : i<j) :
    loss n i j+39=1248*scale n+36*scale i+12*scale j := by
  have h : i≤n := by omega
  have := small n h l
  have := gaps n h j;have := gaps n l j
  have := jump b;have := pos n
  unfold loss rank Spark.rank index order at *
  omega

end Rule30.ForwardLoom.Grid
