import Rule30.MovingReelBallotPins

/-! A common 143-periodic exterior and a patch linear in the number of slots. -/
namespace Rule30.MovingReel.Ballot
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (Base bit lit)
open Rotor.Front.Pair.Compass.Queue.Flare.Back (past)
open Cancel.Feedback.Cascade (Low load pull splice)

def start (u : Code) : Int := -40-4576*↑u.length
def line : Option Bool → Row
  | none => Gauge.wire false
  | some true => Gauge.wire true
  | some false => locked

theorem strip (b : Option Bool) (y : Row) : Low (push b y) (load (line b) 143 y) := by
  intro j l
  cases b with
  | none => rfl
  | some b =>
    cases b
    · rw [push,probe,if_pos l];rfl
    rfl

theorem left (u : Code) : Base (seed u) (start u) (246+start u) := by
  induction u with
  | nil =>
    intro j l
    rw [seed,Gauge.base,periodic]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)
  | cons b u ih =>
    have f : Base (run (load (line b) 143 (seed u)) 143) (start u) (246+start u) := by
      intro j l
      rw [(pull _ _ _).1,splice,if_pos (by unfold start at l;omega)]
      exact ih _ l
    intro j w
    rw [seed,strip _ _ _ (by unfold start at w;omega),
      past f _ (by unfold start at *;rw [List.length_cons] at w;omega)]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem exterior (u : Code) (j : Int) (l : j<start u ∨ -40<j) :
    seed u j=bit (246+j) := by
  rcases l with l|l
  · rw [left u j l];congr 1;omega
  rw [clear u _ l,Gauge.base,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

end Rule30.MovingReel.Ballot
