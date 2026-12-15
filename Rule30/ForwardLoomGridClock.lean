import Rule30.ForwardLoomGridRate

/-! Mount a single gate directly on the retained empty tap.
The loaded Queue clock is real on the entire trajectory. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (raw)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (program)
open Spark (Mount Local empty Gate tap)

def mount (n i : Nat) : Mount where
  ref := panel n
  exponent := 4
  power := dyadic n
  t := ticks n i
  command := index n i

def board (n i j : Nat) (w : Word) := (mount n i).physical (rate n j*launch 0 w)
def clock (n i j : Nat) := (mount n i).clock (dial n j) (start n i j)

variable (n : Nat) {i j k : Nat}

private theorem everyRoom (q : Rotor.Front.Pair.Compass.Queue.Fast.Clock)
    (r : Int) (h : Focus.origin q r) (m : Nat) :
    Focus.origin (Spark.ref q empty m) r :=
  ⟨h.1,fun i hi => Focus.blank q r h (q.P*Spark.shift q empty m) i hi⟩

theorem roomFor : Focus.origin (panel n) (Glass.right program) :=
  everyRoom (Focus.Path.seed program) (Glass.right program) (Focus.room (raw program)) (index n n+1)

theorem period (i j : Nat) : (clock n i j).P=16*rate n j := by
  rw [clock,Mount.rateAt]
  change (panel n).P*rate n j=_
  rw [dyadic]

theorem loadedClock (i j : Nat) : (clock n i j).Loaded program :=
  ((mount n i).saved (dial n j) (start n i j) (Rotor.Front.Pair.Compass.Queue.Fast.shape program).sum).trans
    (Spark.header (Focus.literal program) empty (index n n+1))

theorem localAt (h : i≤n) (j : Nat) (l : k≤index n i) : Local empty (clock n i j) k :=
  (mount n i).light (dial n j) (start n i j) l (prepared n h l)

theorem located (i j : Nat) :
    tap (clock n i j) (index n i)+↑(ticks n i)=Spark.probe (ticks n i) :=
  (mount n i).point (dial n j) (start n i j)

theorem opened (i j : Nat) (w : Word) : Gate (board n i j w) (ticks n i) :=
  (mount n i).opening (rate n j*launch 0 w)

theorem actual (i : Nat) (l : j≤n) :
    run (board n i j (input n i j)) (ticks n i) (Spark.probe (ticks n i))=value n i j := by
  have z : (mount n i).t=(mount n i).ref.P*(baseRate n*duration n i) := by
    change ticks n i=(panel n).P*_
    rw [dyadic,ticks,Nat.mul_assoc]
  have g := (mount n i).contact (rate n j*start n i j) z
  rw [multiplier n l,Nat.mul_assoc,←Nat.mul_add] at g
  rw [board,multiplier n l,Nat.mul_assoc]
  exact g

end Rule30.ForwardLoom.Grid
