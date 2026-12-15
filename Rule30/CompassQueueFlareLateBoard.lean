import Rule30.CompassQueueFlareLateInput

/-! Insert a prepared command list after the two-tap physical OR.
The lower strip is shared by all five possible input rays. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
open Pulse (Word)
open ForwardLoom
open ForwardLoom.Switch (Tape)
open Prefix (alarm)

def delay (v : Tape) := Feed.deadline v.length 483 483
def coord (v : Tape) (i : Int) := i+143*↑(Feed.shifts v.length 483)
def board (v : Tape) (w : Word) := Feed.board v 483 483 (seed w)
def left (v : Tape) : Int := 8-143*(↑(delay v)+1)
def edited (v : Tape) (w : Word) := Copy.flip (run (board v w) 98) (coord v 165)

variable (v : Tape) (w : Word)

theorem delayTime : delay v=5434*v.length+59399 := by
  dsimp [delay,Feed.deadline,Feed.distance,Feed.stretch,ForwardLoom.Switch.coast]
  omega

theorem plate : Base (board v w) (left v) 20 := by
  intro i hi
  have a : i<8-143*(↑(Feed.deadline v.length 483 483)+1) := hi
  rw [board,Feed.board,Toggle.join,if_pos (by dsimp [Toggle.ray];omega),
    Toggle.below _ _ (by omega),Toggle.plain]
  apply same
  unfold left delay
  dsimp [Feed.deadline,Feed.distance,Feed.stretch,ForwardLoom.Switch.coast]
  omega

theorem wall : Base (board v w) (left v-116) 47 := by
  intro i hi
  rw [plate _ _ _ (by omega)]
  apply same
  omega

theorem prelude {t : Nat} (e : t≤483) (i : Int) (a : 8≤i) :
    run (board v w) t (coord v i)=run (seed w) t i := by
  rw [board,Feed.during v (by omega) (ready w) e,coord,Feed.board,Toggle.join,
    if_neg (by dsimp [Toggle.ray];omega),Feed.interior,ForwardLoom.Switch.fuse,
    if_neg (by dsimp [Feed.cut,Toggle.atSite,site];omega),Toggle.east,Int.add_sub_cancel]

theorem pin (i : Int) (a : 8≤i) :
    Copy.flip (board v w) (coord v i)=Feed.board v 483 483 (Copy.flip (seed w) i) :=
  Feed.edited v (by omega) (ready w) (by decide : 0≤483) _ a

theorem firstChange (u : Word) :
    Copy.flip (board v (false::u)) (coord v 74)=board v (true::u) := by
  rw [pin _ _ _ (by decide),firstFlip];rfl

theorem secondChange (a : Bool) (u : Word) :
    Copy.flip (board v (a::false::u)) (coord v 67)=board v (a::true::u) := by
  rw [pin _ _ _ (by decide),secondFlip];rfl

theorem detects :
    alarm.eventually (board v w) ↔ v.foldl ForwardLoom.Switch.act (Feed.state (active w))=.first :=
  Feed.exact v (by omega) (ready w)

theorem report :
    (v.foldl ForwardLoom.Switch.act (Feed.state (active w))=.first →
      first (board v w) (delay v+16)) ∧
    (v.foldl ForwardLoom.Switch.act (Feed.state (active w))≠.first → ¬rings (board v w)) :=
  Feed.schedule v (by omega) (ready w)

theorem diagnostic :
    alarm.eventually (edited v w) ↔
      v.foldl ForwardLoom.Switch.act (Feed.state (other w))=.first := by
  rw [edited,board,coord,Feed.edited v (by omega) (ready w) (by decide : 98≤483) _ (by decide)]
  exact Feed.exact v (by omega) (exchange w)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Late
