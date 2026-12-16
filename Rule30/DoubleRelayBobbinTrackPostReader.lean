import Rule30.DoubleRelayBobbinTrackPostRoute

/-! Use any recovered clock for an arbitrary nonempty cyclic tag execution. Prior physical samples and the initial data suffice to name the next appointment. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

def Live (p : CTS.Program) (w : Word) := ∀i,Fifo.line p w i≠[]

variable (c : Clock) (p : CTS.Program) (w : Word)

def due (i : Nat) (v : Hands) :=
  c.P*(launch 0 w+v.elapsed+skip (3*i) false+Resume.wait c (3*i))
def look (i : Nat) (v : Hands) :=
  let t := due c w i v
  run c.x t (c.tap (3*i+1)+↑t)

def schedule : Nat → Hands
  | 0 => ⟨0,3*w.length⟩
  | i+1 =>
    let v := schedule i
    Walker.advance p i v (look c w i v)

def tick (i : Nat) := due c w i (schedule c p w i)
def pin (i : Nat) := c.tap (3*i+1)+↑(tick c p w i)
def bit (i : Nat) := run c.x (tick c p w i) (pin c p w i)

def state (i : Nat) := Walker.hands p w.length ((code p).row w) i

variable {p w}
theorem capture (h : Live p w) (i : Nat) :
    look c w i (state p w i)=heads p w i := by
  have a : launch 0 w+(state p w i).elapsed=launch (3*i) (Fifo.line p w i) :=
    (Walker.follows p w i (h i)).1
  rw [look,due,a]
  exact Resume.unmask c (3*i) (Fifo.line p w i)

theorem follows (h : Live p w) (i : Nat) : schedule c p w i=state p w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [schedule,ih,capture c h]
    unfold state
    rw [Walker.hands,Walker.reads p w (Walker.follows p w i (h i))]

theorem read (h : Live p w) (i : Nat) : bit c p w i=heads p w i := by
  change look c w i (schedule c p w i)=_
  rw [follows c h,capture c h]

theorem date (h : Live p w) (i : Nat) :
    tick c p w i=c.P*(launch (3*i) (Fifo.line p w i)+skip (3*i) false+Resume.wait c (3*i)) := by
  have a : launch 0 w+(state p w i).elapsed=launch (3*i) (Fifo.line p w i) :=
    (Walker.follows p w i (h i)).1
  rw [tick,follows _ h,due,a]

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
