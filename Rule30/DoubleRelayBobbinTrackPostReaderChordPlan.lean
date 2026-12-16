import Rule30.DoubleRelayBobbinTrackPostReaderChordBoard

/-! One list of absolute probe times for every assignment of bounded length jobs. A late slot can be assigned an arbitrary CM2 input, without changing a single test date. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Chord
open Dovetail (Tile Service)
open Resume (Record)
open Jobs (Job payload service)
def fallback : Job := ([],⟨0,0,0⟩)
def capacity (n : Nat) := n+(payload fallback).length

structure Cast where
  choose : Nat → Job
  fits : ∀n,(payload (choose n)).length≤capacity n

def assign (f : Nat → Job) : Cast where
  choose n := if (payload (f n)).length≤capacity n then f n else fallback
  fits n := by
    split
    · assumption
    unfold capacity;omega

theorem selected (f : Nat → Job) (n : Nat) (l : (payload (f n)).length≤n) :
    (assign f).choose n=f n := by
  have e : (payload (f n)).length≤capacity n := Nat.le_trans l (Nat.le_add_right n (payload fallback).length)
  dsimp only [assign]
  rw [if_pos e]

def page (j : Nat) := threshold Penta.Pulse.source (Penta.Pulse.tick j)
def fromStop (k n : Nat) := k+1000+capacity n
def horizon : Nat → Nat
  | 0 => 0
  | n+1 => Bell.stop (page (fromStop (horizon n) n))

def slot (n : Nat) := fromStop (horizon n) n
def command (n : Nat) := Penta.Pulse.tick (slot n)
def round (n : Nat) := page (slot n)
def probe (n m : Nat) := Bell.probe (round n) m

theorem endAt (n : Nat) : horizon (n+1)=Bell.stop (round n) := rfl

theorem room (n : Nat) :
    horizon n+1000+n≤slot n ∧ slot n≤command n ∧ command n≤round n ∧
    round n≤Bell.rank (round n) := by
  have i := Penta.Pulse.tick_bound (slot n)
  have q := (Bell.position (round n)).1
  refine ⟨?_,i,?_,by omega⟩
  · unfold slot fromStop capacity;omega
  change command n≤threshold Penta.Pulse.source (command n)
  unfold threshold;omega

theorem inside (n m : Nat) (l : m≤n) :
    horizon n+1000+n<probe n m ∧ probe n m≤horizon (n+1) := by
  have u := room n
  have b := Bell.limits (round n) m (by omega)
  rw [endAt];unfold probe;omega

theorem grows (n : Nat) : horizon n+1000+n<horizon (n+1) := by
  have := inside n n (Nat.le_refl _);omega

theorem far (n : Nat) : n≤horizon n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => have := grows n;omega

theorem later (n m k : Nat) (l : m≤n) (b : k≤n+1) :
    probe n m<probe (n+1) k := by
  have := inside n m l
  have := inside (n+1) k b
  omega

namespace Cast
variable (c : Cast)
def offset (n : Nat) := capacity n-(payload (c.choose n)).length
def tile : Nat → Tile
  | 0 => ⟨0,fun _ => false⟩
  | n+1 => update service (c.choose n) (tile n) (c.offset n) (round n)

def stamp (n : Nat) := order service (c.choose n) (c.tile n) (c.offset n)

theorem size (n : Nat) : (c.tile n).stop=horizon n := by
  cases n <;> rfl

theorem exactSlot (n : Nat) :
    (c.tile n).index service (c.choose n) (c.offset n)=slot n := by
  have v := c.fits n
  change (c.tile n).stop+1000+(payload (c.choose n)).length+c.offset n=slot n
  rw [size,offset,slot,fromStop];omega

theorem rank (n : Nat) :
    ((c.tile n).order service (c.choose n) (c.offset n)).rank=command n := by
  change Penta.Pulse.tick ((c.tile n).index service (c.choose n) (c.offset n))=_
  rw [exactSlot];rfl

theorem bound (n : Nat) :
    threshold service.source ((c.tile n).order service (c.choose n) (c.offset n)).rank ≤
    Bell.rank (round n) := by
  rw [rank];exact (room n).2.2.2

end Cast

end Chord

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
