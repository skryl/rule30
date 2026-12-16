import Rule30.DoubleRelayBobbinTrackPostDovetailQuotient

/-! A simultaneous raw arrival at site 164 is highly restrictive on a common western stage. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Collision

theorem short {α : Type} (t : Tile) (s : Service α) (a : α) (n : Nat) :
    let i := (t.order s a n).rank
    (t.clock s a).distance (3*i+1)≤3*scale (t.clock s a) i := by
  intro i
  have e := t.lower s a (3*i+1)
  have y : t.stop+1000+(s.payload a).length+n≤i := t.boundary s a n
  have l : 3*i+1<2^(3*i+1) := Nat.lt_two_pow_self
  have u : 2^(3*i+1)≤s.period a*2^(3*i+1) :=
    Nat.le_mul_of_pos_left _ (s.positive a)
  have d : (t.clock s a).d=38 := rfl
  unfold Tile.edge Clock.tap at e
  change _≤3*(s.period a*2^(3*i+1))
  omega

def queue (S R : Nat) :=
  Reader.Leak.unpack (Reader.Leak.parse (turns S R-70*(date S R-hops S R-126)))

variable {α : Type} (t : Tile) (s : Service α) (a : α) (n : Nat)
local notation "D" => t.order s a n
local notation "C" => t.clock s a
local notation "I" => Record.rank (t.order s a n)
local notation "S" => scale (t.clock s a) (Record.rank (t.order s a n))

/-- For any period avoiding the odd part of the courier delay,
the moving scale and receipt date suffice. No other coordinates
or knowledge of either tape are needed. -/
theorem receipt (h : s.period a%8045≠0) :
    date S (D).receipt=(D).date ∧ hops S (D).receipt=(D).hops ∧
    queue S (D).receipt=HiddenTile.Ivy.Fifo.line s.source (s.payload a) I := by
  have e : (D).date=S*count C I (HiddenTile.Ivy.Fifo.line s.source (s.payload a) I) :=
    arithmetic C (s.ongoing a) I
  have f : (C).distance (3*I+1)+126+(D).hops=(D).date := by
    have g := t.site s a n
    change (C).tap (3*I+1)+↑(D).date=(164:Int)+↑(D).hops at g
    rw [Clock.tap,show (C).d=38 from rfl] at g
    omega
  have u : (S)%8045≠0 := clean h _
  have y := recover u (short t s a n) (f.trans e) (R:=(D).receipt) (by rw [Record.receipt,e])
  have z := y.2.1.trans e.symm
  refine ⟨z,y.2.2,?_⟩
  rw [queue,y.1,z,y.2.2,show (D).date-(D).hops-126=(C).distance (3*I+1) by omega,
    count,Nat.add_sub_cancel]
  have b := Reader.Leak.bodyOf C (s.ongoing a) I
  rw [Reader.stripped _ (s.ongoing a)] at b
  rw [b,Reader.Leak.inverse]

end Collision

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
