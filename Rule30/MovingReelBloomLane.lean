import Rule30.MovingReelBloomWire

/-!
Independent symbols concatenate on one output clock. The same western
row represents the entire remaining input at every return.
-/
namespace Rule30.MovingReel.Bloom
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race hiding seed
open Rotor.Front.Pair.Compass.Queue.Flare (lit bit)
open Cancel.Feedback.Cascade (Low Mount pull splice Stamp)
open Gauge (base wire rail Shield)
open Ballot (Marked)
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (emit)

def image (w : Word) := w.flatMap (emit program)
def field : Word → Row → Row
  | [],y => y
  | b::w,y => push b (field w y)

variable {x y z : Row} {b : Bool} {k : Nat} {v w : Word}

theorem tight (w : Word) (a : Clear y) : Clear (field w y) := by
  induction w with
  | nil => exact a
  | cons b w ih => exact clear b ih

theorem hold (f : Marked z (push b y)) (a : Clear y) : Marked (run z (duration b)) y := by
  cases b
  · have m : Mount (wire false) y (rail z false) z 11 := by
      refine ⟨f.1,?_,fun _ l=>Gauge.aligned f.2 (by omega) false⟩
      intro j l
      rw [rail,if_neg (by decide),Cancel.Feedback.Cascade.mask,if_neg (by omega)]
    refine ⟨m.endLow (by intro j h _;rw [short,a.weak _ h]),?_⟩
    rw [Shield,show duration false=11 from rfl,m.sameStamp (Nat.le_refl 11) _,
      rail,if_neg (by decide)]
    exact (Stamp.after f.2 11).2
  exact (Ballot.Marked.put (b:=true) f a.weak).1

theorem Ready.high (f : Ready z (push true y)) (a : Clear y) :
    Marked (run z 143) y := by
  rcases f with q|q
  · rw [q];exact Ballot.set a.weak
  exact (Ballot.Marked.put (b:=true) q a.weak).1

theorem Ready.next (f : Ready z (push b y)) (a : Clear y) :
    Ready (run z (duration b)) y := by
  rcases f with q|q
  · rw [q]
    cases b
    · left
      funext j
      rw [push,(pull _ _ _).1,splice]
      split
      · rfl
      rw [show duration false=11 from rfl,short,a.weak _ (by omega)]
    exact .inr (Ballot.set a.weak)
  exact .inr (hold q a)

theorem ticks (b : Bool) : duration b=11*(emit program b).length := by cases b <;> rfl

theorem symbol (f : Ready z (push b y)) (a : Clear y) (l : k<(emit program b).length) :
    (emit program b)[k]?=some (run z (11*k) (-127)) := by
  rw [f.read a (by rw [ticks];omega)]
  cases b
  · rw [show k=0 by change k<1 at l;omega,wire,if_neg (by decide),Gauge.phase]
    decide +kernel
  exact generated k l

theorem Ready.advance (f : Ready z (field w y)) (a : Clear y) :
    Ready (run z (11*(image w).length)) y ∧
    ∀k<11*(image w).length,¬lit (run z k) := by
  induction w generalizing z with
  | nil => exact ⟨f,by simp [image]⟩
  | cons b w ih =>
    rw [field] at f
    have r := ih (f.next (tight w a))
    rw [image,List.flatMap_cons,List.length_append,Nat.mul_add,←ticks,run_add]
    refine ⟨r.1,?_⟩
    intro k l
    by_cases q : k<duration b
    · exact f.dark (Nat.le_of_lt q)
    rw [show k=duration b+(k-duration b) by omega,run_add]
    exact r.2 _ (by unfold image;omega)

theorem marked (f : Marked z (field w y)) (a : Clear y) :
    Marked (run z (11*(image w).length)) y := by
  induction w generalizing z with
  | nil => exact f
  | cons b w ih =>
    rw [field] at f
    rw [image,List.flatMap_cons,List.length_append,Nat.mul_add,←ticks,run_add]
    exact ih (hold f (tight w a))

theorem written (f : Ready z (field w y)) (a : Clear y) (d : true∈w) :
    Marked (run z (11*(image w).length)) y := by
  induction w generalizing z with
  | nil => contradiction
  | cons b w ih =>
    rw [field] at f
    rw [image,List.flatMap_cons,List.length_append,Nat.mul_add,←ticks,run_add]
    rcases List.mem_cons.mp d with e|e
    · subst b
      exact marked (f.high (tight w a)) a
    exact ih (f.next (tight w a)) e

end Rule30.MovingReel.Bloom
