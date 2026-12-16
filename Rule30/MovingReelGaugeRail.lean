import Rule30.MovingReelGaugeApproach

/-!
A cold pulse writes a marker in an empty receiver and leaves an
existing one set. A zero slot also preserves both possible states.
-/
namespace Rule30.MovingReel.Gauge
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit lit first)
open Cancel.Feedback (wall feed visit finish target send)
open Cancel.Feedback.Cascade (Low Stamp Ideal Mount reference load pull splice model)
open HiddenTile.Ivy.Fifo (Word)

def wire (b : Bool) := if b then reference 0 314 2 else base
def rail (z : Row) (b : Bool) := if b then model 0 314 2 z else Cancel.Feedback.Cascade.mask 314 z
def put (b : Bool) (v : Row) := load (wire b) 143 v
def seed : Word → Row
  | [] => check
  | b::u => put b (seed u)

variable {x y z : Row} {b a : Bool} {k : Nat}

theorem lowSignal : send (Cancel.Feedback.phase 2)=false := by decide +kernel

theorem blankReturn : run (wire false) 143=base := by
  funext j
  rw [wire,if_neg (by decide),phase]
  rw [base,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem pulseReturn : run (wire true) 143=target false := by
  rw [wire,if_pos rfl,reference,←run_add,show 314+143=finish 0 2 by decide,
    Cancel.Feedback.complete,lowSignal]

theorem returns (b : Bool) : Low (run (wire b) 143) base := by
  cases b
  · rw [blankReturn];exact fun _ _=>rfl
  intro j l
  rw [pulseReturn,Cancel.Feedback.low _ l,wall,base,periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem idle (l : k≤143) (b : Bool) : ¬lit (run (wire b) k) := by
  cases b
  · exact safe k
  rw [wire,if_pos rfl,reference,←run_add]
  exact Cancel.Feedback.darkBefore _ _ (by change 314+k≤457;omega)

theorem clearEach (b : Bool) (x : Row) : Clear (put b x) := by
  intro j w
  have q := (pull (wire b) 143 x).2 0 (Nat.zero_le _) j (by omega)
  rw [run,run] at q
  rw [put,q]
  cases b
  · rfl
  rw [wire,if_pos rfl,reference,Cancel.Feedback.behind 0 2
    (by change (-441:Int)+314<j;omega)]
  rfl

theorem clear (u : Word) : Clear (seed u) := by
  cases u
  · exact fun _ l=>openField (by omega)
  exact clearEach _ _

theorem ideal (a : Shield z) : Ideal 0 314 2 (model 0 314 2 z) := by
  constructor
  · intro j l
    rw [model,if_pos l,reference]
  rw [Stamp,Center.words_equal (y:=z) (b:=6)
    (fun i _=>by rw [model,if_neg (by omega)])]
  exact a

theorem aligned (a : Shield z) (l : k≤143) (b : Bool) :
    Low (run (rail z b) k) (run (wire b) k) := by
  cases b
  · intro j w
    rw [rail,if_neg (by decide),wire,if_neg (by decide),phase,(Stamp.after a _).1 _ w]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by unfold Cancel.color;omega)
  rw [rail,if_pos rfl,wire,if_pos rfl,reference,←run_add]
  exact (ideal a).through (by decide) (by change 314+k≤457;omega)

theorem restored (a : Shield z) (b : Bool) : Shield (run (rail z b) 143) := by
  cases b
  · exact (Stamp.after a 143).2
  rw [rail,if_pos rfl,show 143=132+11 by decide,run_add]
  exact (((ideal a).contact (by decide)).renew lowSignal).2

theorem mounted (h : Low z (put b y)) (a : Shield z) :
    Mount (wire b) y (rail z b) z 143 := by
  refine ⟨h,?_,fun _ l=>aligned a l b⟩
  intro j l
  cases b
  · rw [rail,if_neg (by decide),Cancel.Feedback.Cascade.mask,if_neg (by omega)]
  rw [rail,if_pos rfl,model,if_neg (by omega)]

end Rule30.MovingReel.Gauge
