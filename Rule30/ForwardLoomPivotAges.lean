import Rule30.ForwardLoomPivotLanguage

/-! Both operands act by ordinary forward time translations.
The first operand chooses an initial phase. The second advances
it by the raw suffix rank. All rows use the same total budget. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch added body limit)
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path (elapsed state reaches)
open Spark.Source (program)

def budget (n : Nat) := 2^(3*index n)
def cycle (n : Nat) := 2^(3*index n+4)
def rank (n i : Nat) (v : Word) := 2^(3*span n i)*body v
def anchor (n i : Nat) := rank n i (tail n i i)
def phase (n i : Nat) := cycle n-anchor n i
def initial (n i : Nat) (v : Word) := phase n i+rank n i v
def delay (n i : Nat) (u : Word) := anchor n i+launch 0 u
def age (n i : Nat) (u : Word) := budget n-delay n i u
def order (n i j : Nat) := 3*span n i+6*boundary n j+1

variable (n : Nat) {i j : Nat} {u : Word} {s : Bits}

theorem start (h : u.length=span n i) (v : Word) :
    rank n i v+launch 0 u=launch 0 (u++v) := by
  rw [added,limit,h,Nat.zero_add];rfl

theorem nominal (h : u.length=span n i) :
    delay n i u=launch 0 (u++tail n i i) := start n h _

theorem enough (h : u.length=span n i) (l : i≤n) : delay n i u≤budget n := by
  rw [nominal n h]
  apply Nat.le_trans (Rotor.Front.Pair.Compass.Queue.range 0 _).2
  apply Nat.pow_le_pow_right (by decide)
  have b := lengthIn n (canonical n i) l l
  rw [input,List.length_append,width n (canonical n i)] at b
  rw [limit,List.length_append,h]
  have := margin n;omega

theorem within (l : i≤n) : anchor n i≤cycle n := by
  have b := enough n (width n (canonical n i)) l
  have h : budget n≤cycle n := Nat.pow_le_pow_right (by decide) (by omega)
  unfold delay at b;omega

theorem aligned (h : u.length=span n i) (l : i≤n) (v : Word) :
    initial n i v+delay n i u=cycle n+launch 0 (u++v) := by
  rw [←start n h,initial,phase,delay]
  have := within n l;omega

theorem finish (h : u.length=span n i) (l : i≤n) :
    delay n i u+age n i u=budget n :=
  Nat.add_sub_of_le (enough n h l)

theorem clicked (l : i≤n) : initial n i (tail n i i)=cycle n :=
  Nat.sub_add_cancel (within n l)

theorem legal (h : valid n i s) (l : i≤n) :
    launch 0 (full n i s)+age n i (pre s)=launch (3*index n) [] := by
  rw [full,input,←nominal n (width n h),finish n (width n h) l,
    Rotor.Front.Pair.Compass.Queue.vacant];rfl

theorem elapsedAt (h : valid n i s) (l : i≤n) :
    elapsed program (full n i s) (index n)=age n i (pre s) := by
  have a := (reaches (p:=program) (w:=full n i s) (k:=index n) (first n h l).2).2
  have d : (state program (full n i s) (index n)).tape=[] := (first n h l).1
  rw [d,←legal n h l] at a
  exact Nat.add_left_cancel a

end Rule30.ForwardLoom.Pivot
