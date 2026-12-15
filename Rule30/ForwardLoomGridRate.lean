import Rule30.ForwardLoomGridList

/-! The reference and dial are fixed by size. The initial age
multiplier and Queue period vary with the middle operand alone.
The gate's command and physical date vary with the outer one. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Spark (ref Ready empty fitted tap)
open Spark.Source (program)
open Lens (factor)

def panel (n : Nat) := ref (Focus.Path.seed program) empty (index n n+1)
def selected (n : Nat) := Dial.compile (panel n) (trials n n)
def baseRate (n : Nat) := factor (selected n)
def dial (n j : Nat) := selected n+baseRate n*correction n j
def rate (n j : Nat) := factor (dial n j)
def ticks (n i : Nat) := 16*baseRate n*duration n i
def value (n i j : Nat) :=
  (panel n).row (baseRate n*date n i j) (tap (panel n) (index n i))

variable (n : Nat) {i j k : Nat}

theorem multiplier (l : j≤n) : rate n j=baseRate n*adjust n j := by
  rw [rate,dial,←fits n l,factor,factor,Nat.mul_add,Nat.mul_add (baseRate n),Nat.mul_one,Nat.mul_left_comm (baseRate n)]
  unfold baseRate factor;omega

theorem prepared (h : i≤n) (l : k≤index n i) : Ready empty (panel n) k :=
  fitted _ _ (have := top n h;by omega)

theorem on (h : i≤n) : value n i i=true := by
  have g := (prepared n h (Nat.le_refl _)).stretch (dial n i) 0 []
  rw [tap,Lens.tap,Lens.row,Rotor.Front.Pair.Compass.Queue.vacant,←rate,multiplier n h] at g
  rw [value,joint n h,←Nat.mul_assoc]
  exact g

theorem low (h : i≤n) (l : j≤n) (a : j≠i) : value n i j=false :=
  Dial.sound (panel n) (clear n (Nat.le_refl _)) (trial n i j) (contains n h l a)

theorem chosen (h : i≤n) (l : j≤n) : value n i j=true ↔ j=i := by
  by_cases a : j=i
  · subst j;exact iff_of_true (on n h) rfl
  rw [low n h l a];exact iff_of_false Bool.false_ne_true a

theorem dyadic : (panel n).P=2^4 := rfl

theorem timing (h : i≤n) : ticks n i=16*rate n i*age n i := by
  rw [ticks,duration,multiplier n h,Nat.mul_assoc 16,Nat.mul_assoc 16,Nat.mul_assoc (baseRate n)]

end Rule30.ForwardLoom.Grid
