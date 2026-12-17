import Rule30.PentaTollEastStrikeGridFifoCadenceScan

/-! The reader's only observations are samples of one bit stream.
Its clock search, polarity corrections, timing, two hands and final
decision at each command are reconstructed from those samples. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open TrackChime.Cycle (Board)
open ForwardLoom.Spur.Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 1300

namespace Settings
variable (c : Settings) (f : Bits)

def atRank (r n : Nat) := c.read f r n (c.tap f r)
def bias (i : Nat) := Queue.skip (3*i) false+
  2^(3*i+1)*(if c.atRank f (3*i+1) 0 then 105 else 70)
def baseline (i n : Nat) :=
  Queue.launch (3*i) Quarter.marker+c.bias f i+Quarter.width i*n
def test (i n : Nat) := c.atRank f (3*i+26) (c.baseline f i n)
def offset (i : Nat) := c.bias f i+Quarter.width i*Quarter.count (c.test f i)
def date (i : Nat) (h : Hands) := TrackTriplet.first c.tape+h.elapsed+c.offset f i
def check (i : Nat) (h : Hands) (d : Nat) := c.atRank f (3*i+d) (c.date f i h)

def hands : Nat → Hands
  | 0 => ⟨0,3*(TrackTriplet.init c.tape).length⟩
  | i+1 =>
    let v := hands i
    ForwardLoom.Spur.Walker.advance (Track.Latch.table c.program) i v (c.check f i v 1)

def bit (i d : Nat) := c.check f i (c.hands f i) d
def accepts (i : Nat) := (i%8==0) && c.bit f i 1 && c.bit f i 26

end Settings

variable {P w : Word} (a : Board P w)

theorem level (r n : Nat) :
    (settings a).atRank (trace a.x) r n=a.device.row n (a.device.tap r) := fetched a _ _

theorem bias (i : Nat) : (settings a).bias (trace a.x) i=Quarter.bias a.device i := by
  rw [Settings.bias,level,a.device.zero]
  rfl

theorem test (i : Nat) : (settings a).test (trace a.x) i=Quarter.test a.device i := by
  funext n
  rw [Settings.test,level,Settings.baseline,bias]
  rfl

theorem offset (i : Nat) : (settings a).offset (trace a.x) i=Quarter.offset a.device i := by
  rw [Settings.offset,bias,test]
  rfl

theorem query (i : Nat) (v : Hands) (d : Nat) :
    (settings a).check (trace a.x) i v d =
      run a.x (Quarter.due a i v) (a.device.tap (3*i+d)+↑(Quarter.due a i v)) := by
  rw [Settings.check,level,Settings.date,offset]
  rfl

theorem tracked (i : Nat) : (settings a).hands (trace a.x) i=Quarter.hands a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Settings.hands,Quarter.hands,ih]
    rw [query]
    rfl

theorem measured (i d : Nat) : (settings a).bit (trace a.x) i d=Quarter.bit a i d := by
  rw [Settings.bit,tracked,query]
  rfl

theorem accepts (i : Nat) :
    (settings a).accepts (trace a.x) i=true ↔ Quarter.high a i := by
  rw [Settings.accepts,measured,measured,Quarter.high]
  simp [and_assoc]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader
