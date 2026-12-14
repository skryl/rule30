import Rule30.TransitSenseCone

/-!
A constructive search for a receiver with a prescribed nonzero
linear test. Prepending a program cell and a blank cell gives two
branches. The XOR of their next derivatives is the current derivative.
This identity lets the compiler choose one program bit at a time,
without a search over all program words.
-/
namespace Rule30.Transit.Sense
open Arithmetic (Tape)
open Ruler (frame)
open Time (Line)

/-- One source row per input. -/
abbrev Bank := Nat → Row

def load (u : Bank) (a : Int) (y : Tape) (d : Nat) : Bank :=
  fun k i => if a≤i then u k i else
    if a-↑(2*d)<i then (if (a-i).toNat%2=1 then y (a-i).toNat else false) else false

def push (u : Bank) (a : Int) (b : Bool) : Bank :=
  fun k i => if a≤i then u k i else if i=a-1 then b else false

def setFirst (b : Bool) (y : Tape) : Tape := fun i => if i=1 then b else y (i-2)

theorem load_patch (x : Row) (a : Int) (y : Tape) (d : Nat) :
    load (frame x) a y d = patch x a d y false := by
  funext k i
  simp [load,patch]

theorem load_push (u : Bank) (a : Int) (y : Tape) (d : Nat) (b : Bool) :
    load u a (setFirst b y) (d+1)=load (push u a b) (a-2) y d := by
  funext k i
  unfold load
  rw [show a-2-↑(2*d) = a-↑(2*(d+1)) by omega]
  by_cases h : a≤i
  · rw [if_pos h,if_pos (show a-2≤i by omega),push,if_pos h]
  rw [if_neg h]
  by_cases lo : a-2≤i
  · rw [if_pos lo,push,if_neg h]
    by_cases e : i=a-1
    · rw [if_pos e,if_pos (show a-↑(2*(d+1))<i by omega),show (a-i).toNat=1 by omega]
      rfl
    rw [if_neg e,show (a-i).toNat=2 by omega]
    simp
  rw [if_neg lo,show (a-2-i).toNat=(a-i).toNat-2 by omega,
    show ((a-i).toNat-2)%2=(a-i).toNat%2 by omega,setFirst,
    if_neg (show (a-i).toNat≠1 by omega)]

private theorem tick (x : Row) (t : Nat) (a : Int) :
    Time.change (signal x a) t = (frame x t (a+1) || frame x t (a+2)) := by
  rw [Time.change,signal,signal,Ruler.add]
  change ((frame x t (a+1-1) ^^ (frame x t (a+1) || frame x t (a+1+1))) ^^ frame x t a) = _
  rw [show a+1-1=a by omega,show a+1+1=a+2 by omega]
  exact (show ∀ u v : Bool, ((u ^^ v) ^^ u)=v by decide) _ _

theorem split (u : Bank) (a : Int) (k : Nat) :
    Time.change (Time.sum (signal (push u a false k) (a-2))
      (signal (push u a true k) (a-2))) = Time.neg (signal (u k) a) := by
  have e : Rightmost (push u a false k) (push u a true k) (a-1) := by
    constructor
    · simp [push,show ¬a≤a-1 by omega]
    exact fun i hi => by simp [push,show a≤i by omega]
  funext t
  have f := Ruler.front e t
  have g (b : Bool) : frame (push u a b k) t a=frame (u k) t a :=
    Ruler.same (a:=a) (fun i hi => by simp [push,hi]) t a (Int.le_refl _)
  rw [show Time.change (Time.sum _ _) t= _ from Time.diff_sum _ _ 1 t]
  change (Time.change _ t ^^ Time.change _ t)=_
  rw [Time.diff,Time.diff,tick,tick,show a-2+1=a-1 by omega,show a-2+2=a by omega,g,g]
  exact (show ∀ u v w : Bool, u≠v → ((u || w) ^^ (v || w))= !w by decide) _ _ _ f.1

def column (u : Bank) (a : Int) (j : Nat) : Line :=
  fun k => Time.diff (signal (u k) a) (j+1) 0

theorem branches (u : Bank) (a : Int) (j : Nat) :
    column u a j = Time.sum (column (push u a false) (a-2) (j+1))
      (column (push u a true) (a-2) (j+1)) := by
  funext k
  simp only [column,Time.sum]
  rw [← Time.diff_sum,Time.diff_one _ (j+1),split]
  have e : Time.change (Time.neg (signal (u k) a)) = Time.change (signal (u k) a) := by
    funext t
    exact (show ∀ u v : Bool, (!u ^^ !v)=(u ^^ v) by decide) _ _
  rw [Time.diff_one,Time.diff_one,e]

theorem original (x : Row) (a : Int) (j : Nat) :
    column (frame x) a j = Time.diff (Time.change (signal x a)) j := by
  funext k
  have t (v : Row) : Time.change (Time.neg (signal v a)) = Time.change (signal v a) := by
    funext i
    exact (show ∀ u v : Bool, (!u ^^ !v)=(u ^^ v) by decide) _ _
  have p := phase x a k (j+1) 0
  rw [Time.diff_one,Time.diff_one,t,t,Nat.add_zero] at p
  rw [column,Time.diff_one]
  exact p

end Rule30.Transit.Sense
