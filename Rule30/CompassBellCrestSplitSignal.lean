import Rule30.CompassBellCrestSplitVerdict
import Rule30.CompassBellApertureSevenSocket

/-!
Independent left and right unary operands. At a fixed common
clock size the left rail depends only on n. The right 67-cell
disturbance depends only on m. Neither compares the counts.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Watched (alarm)
open Watched.Control (First)
open Watched.Control.Seven (row wall clock left right)
open Watched.Control.Seven.Edge
open Pulse (Word)

def base (h : Nat) := Input.fuel h/10+1
def distance (h m : Nat) := base h+m
def deadline (h n : Nat) := 70*distance h n
def limit (h : Nat) := distance h (2^h)
def endAt : Nat → Nat
  | 0 => 100+100*limit 0
  | h+1 => endAt h+100+100*(limit h+limit (h+1))

def ship (h m : Nat) : Row := fun i =>
  if i≤↑(reach (distance h m)) then row (train (distance h m) stone) i
    else decide (i=↑(endAt h))

def board (h m n : Nat) := window 0 (deadline h n) (ship h m)

theorem enough (h k : Nat) : 7*Input.fuel h+7≤deadline h k := by
  unfold deadline distance base
  omega

theorem opening (h m : Nat) : Stable (ship h m) := by
  intro i g
  rw [ship,if_pos (by omega)]
  exact left _ _ g

theorem arrival (h m : Nat) : Watched.Control.First (ship h m) (deadline h m) := by
  apply persistent (opening h m)
  intro j l
  rw [ship,if_pos (by omega),row,Watched.Control.Seven.right]

theorem first (h m n : Nat) (g : m<n) :
    Watched.Control.First (board h m n) (deadline h m) := by
  exact kept (opening h m) (arrival h m) (by unfold deadline distance;omega)

theorem silent (h m n : Nat) (g : n≤m) : ¬alarm.eventually (board h m n) :=
  muted (opening h m) (fun i l => (arrival h m).2 i (by unfold deadline distance at *;omega))

theorem compares (h m n : Nat) : alarm.eventually (board h m n) ↔ m<n := by
  by_cases g : m<n
  · exact iff_of_true ⟨_,(first h m n g).1⟩ g
  exact iff_of_false (silent h m n (by omega)) g

theorem exact (a : Input) : alarm.eventually (board a.h a.m a.n) ↔
    Halts CTS.next target.marked (initial a.seed) := (compares ..).trans a.verdict.symm

theorem west (h m n : Nat) (i : Int) (l : i≤0) :
    board h m n i=schedule 0 (deadline h n) (-i).toNat := if_pos l

theorem east (h m n : Nat) (i : Int) (l : 0<i) :
    board h m n i=ship h m i := if_neg (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
