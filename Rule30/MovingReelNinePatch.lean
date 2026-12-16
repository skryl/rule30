import Rule30.MovingReelNinePlate

/-!
Both exteriors are fixed. One common support bound works for every
binary assignment of the given width and either veto setting.
-/
namespace Rule30.MovingReel.Nine
open Rotor.Front.Pair.Compass.Queue.Flare (bit Base)
open Rotor.Front.Pair.Compass.Queue.Flare.Back (past)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race (periodic)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track.Nine (initialIndex index extent)
open DoubleRelay.Bobbin.Track.Timing (ones)
open Horn (Live Open)
open Gauge (base)

def start (n m : Nat) : Int := -17-2816*↑(7*(n+m)+2 : Nat)

variable {e : Word} {m : Nat} {b : Bool} {j : Int}

theorem restore (b : Bool) (e : Word) (m : Nat) :
    Live (run (board b e m) (88*(index e m+1))) base := by
  rw [Nat.mul_succ,run_add]
  exact deliver (b:= !b) (reached b e m) Horn.fresh.opened

theorem openBoard (b : Bool) (e : Word) (m : Nat) : Open (board b e m) :=
  (loaded _).field _ _

theorem allowance (e : Word) (m : Nat) : index e m<7*(e.length+m)+2 := by
  have g : ones e≤e.length := List.length_filter_le _ _
  unfold index initialIndex extent;omega

theorem finite (b : Bool) (e : Word) (m : Nat) (l : j<start e.length m ∨ -17<j) :
    board b e m j=bit (246+j) := by
  rcases l with l|l
  · have g := restore b e m
    have f : Base (run (board b e m) (88*(index e m+1))) (-17) (246-17) := by
      intro i h
      rw [g.low _ (by omega),base,periodic]
      exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
    have d := allowance e m
    rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past f j (by unfold start at l;omega)]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  rw [(openBoard b e m).top l,base,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

end Rule30.MovingReel.Nine
