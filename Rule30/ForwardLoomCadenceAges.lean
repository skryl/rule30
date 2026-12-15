import Rule30.ForwardLoomCadenceSource

/-! Before any prefix is chosen the board has one common opening.
A prefix starts at a different ordinary time on that board. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch added limit body)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (elapsed state reaches)
open Spark.Source (program)

def radix (n : Nat) := 2^(3*span n)
def initial (n : Nat) (v : Word) := radix n*body v
def allowance (n : Nat) := Spark.Source.age n+1+2^(30*(n+1))*body (extra n)
def budget (n : Nat) := radix n*allowance n
def delay (u : Word) := launch 0 u
def age (n : Nat) (u : Word) := budget n-delay u
def order (n j : Nat) := 3*span n+Spark.Source.order n j

variable (n : Nat) {j : Nat} {u : Word} {s : Flags}

theorem start (h : u.length=span n) (v : Word) :
    initial n v+delay u=launch 0 (u++v) := by
  rw [added,limit,h,Nat.zero_add];rfl

theorem enough (h : u.length=span n) : delay u≤budget n := by
  have b := (Rotor.Front.Pair.Compass.Queue.range 0 u).2
  rw [limit,h,Nat.zero_add] at b
  exact Nat.le_trans b (Nat.le_mul_of_pos_right _ (by unfold allowance;omega))

theorem finish (h : u.length=span n) : delay u+age n u=budget n :=
  Nat.add_sub_of_le (enough n h)

theorem divisible (l : j≤n+1) :
    initial n (tail n j)+budget n=radix n*(launch 0 (Spark.Source.input n j)+Spark.Source.age n) := by
  rw [initial,budget,←Nat.mul_add,←complete n l,added,limit,lengthTail n l,Nat.zero_add,
    Rotor.Front.Pair.Compass.Queue.formula 0,allowance]
  congr 1
  rw [show 3*(10*(n+1))=30*(n+1) by omega]
  omega

theorem arrival :
    initial n (tail n (n+1))+budget n=2^(3*index n) := by
  rw [divisible n (Nat.le_refl _),show Spark.Source.input n (n+1)=Spark.Source.full n from rfl,
      Spark.Source.arrival,index,Nat.mul_add,Nat.pow_add];rfl

theorem sample (l : j<n+1) :
    ∃v,initial n (tail n j)+budget n=2^(order n j)*v ∧ v%2=1 := by
  obtain ⟨v,e,g⟩ := Spark.Source.sample n j l
  refine ⟨v,?_,g⟩
  rw [divisible n (Nat.le_of_lt l),e,order,Nat.pow_add,Nat.mul_assoc];rfl

theorem legal (h : valid n s) :
    launch 0 (full n s)+age n (pad s)=launch (3*index n) [] := by
  rw [full,input,←start n (width h),Nat.add_assoc,finish n (width h),arrival,
    Rotor.Front.Pair.Compass.Queue.vacant]

theorem duration (h : valid n s) :
    elapsed program (full n s) (index n)=age n (pad s) := by
  have a := (reaches (p:=program) (w:=full n s) (k:=index n) (first n h).2).2
  have d : (state program (full n s) (index n)).tape=[] := (first n h).1
  rw [d,←legal n h] at a
  exact Nat.add_left_cancel a

end Rule30.ForwardLoom.Cadence
