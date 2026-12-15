import Rule30.CompassGrowthCounterRacePairTagWave

/-!
A common board for an arbitrarily long inert approach.
Two independently launched fields meet on the final one or two
symbols. The initial tie is also a reference for the one-cell launch.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
open Queue.Flare (bit)
open Stop (detector)
open Beacon (Marker)

abbrev Kind := Option Bool
def west (n : Nat) : Kind → Nat
  | none => n+1
  | some _ => n
def east (n : Nat) : Kind → Nat
  | some false => n+1
  | _ => n

def board (n : Nat) (k : Kind) := Cancel.seed (west n k) (east n k)
def count (n : Nat) := 26*(n+1)+1
def turn (n : Nat) := 11*count n
def tap (n j : Nat) := Cancel.meet n+7+11*j
def clock (t : Nat) := bit (16+39*↑t)

variable {n t i : Nat} {k : Kind}

theorem turn_eq (n : Nat) : turn n=Cancel.meet n+8 := by
  unfold turn count Cancel.meet Cancel.base
  omega

theorem point (n j : Nat) : turn n+11*j=tap n j+1 := by
  rw [turn_eq,tap]
  omega

theorem fields (n : Nat) (k : Kind) : n≤west n k ∧ n≤east n k := by
  rcases k with _|(_|_) <;> simp [west,east]

theorem ahead {j : Int} (l : Cancel.right (west n k)+↑t<j)
    (u : j<head (east n k+1)-↑(t/2)) : run (board n k) t j=run ether t j := by
  rw [board,Cancel.ahead _ _ _ l,before _ _ u]

theorem leading (k : Kind) (h : i<count n) : run (board n k) (11*i) 8=false := by
  have a := fields n k
  rw [ahead (by unfold Cancel.right Cancel.meet Cancel.base count at *;omega)
      (by unfold head count at *;omega),periodic,Queue.Flare.same (j:=20) (by omega)]
  decide

theorem short_first (n : Nat) :
    Queue.Flare.first (board n none) (turn n+15) := by
  rw [turn_eq,show Cancel.meet n+8+15=Cancel.meet n+23 by omega]
  exact Cancel.yWins (Nat.lt_succ_self _)

theorem long_first (n : Nat) :
    Queue.Flare.first (board n (some false)) (turn n+26) := by
  rw [turn_eq,show Cancel.meet n+8+26=Cancel.meet n+34 by omega]
  exact Cancel.xWins (Nat.lt_succ_self _)

theorem never (n : Nat) : ¬detector.eventually (board n (some true)) := Cancel.silent _

theorem marker (n j : Nat) : Marker (run (board n (some true)) (tap n j)) 0 := by
  rw [tap,Nat.add_assoc,run_add]
  exact Cancel.recurring (Cancel.caught n) j

variable {z : Row}

theorem marker_read (a : Marker z 0) : step z 8=true ∧ step z 9=false := by
  have e : z 7=true := by rw [a.base _ (by decide)];decide
  change localRule (z 7) (z 8) (z 9)=true ∧ localRule (z 8) (z 9) (z 10)=false
  rw [e,show z 8=false from a.one,show z 9=false from a.two,show z 10=false from a.three]
  decide

theorem positive (n j : Nat) :
    let z := run (board n (some true)) (turn n+11*j)
    z 8=true ∧ z 9=false := by
  rw [point]
  exact marker_read (marker n j)

theorem light (n : Nat) : Incoming (run (upper (n+1)) (tap n 0)) := by
  have g := (incoming (n+1)).run (tap n 0)
  unfold Queue.Flare.Wave at g
  rw [show (18+tap n 0)%26=2 by unfold tap Cancel.meet Cancel.base;omega,
    show Queue.Flare.center (Queue.Flare.site (11*(n+1)+1)) (18+tap n 0)=8 by
      unfold Queue.Flare.center Queue.Flare.site tap Cancel.meet Cancel.base;omega] at g
  unfold Incoming Queue.Flare.Wave
  apply g.phase
  unfold Queue.Flare.phase tap Cancel.meet Cancel.base
  omega

theorem short_read (n : Nat) : run (board n none) (turn n) 8=false := by
  rw [board,Cancel.ahead _ _ _ (by
     simp only [west,Cancel.right,Cancel.meet,Cancel.base,turn,count];omega)]
  rw [show turn n=tap n 0+1 by unfold tap turn count Cancel.meet Cancel.base;omega,run]
  exact (light n).read

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
