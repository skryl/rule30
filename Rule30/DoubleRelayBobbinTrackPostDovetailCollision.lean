import Rule30.DoubleRelayBobbinTrackPostDovetailWriter
import Rule30.DoubleRelayBobbinTrackPostReaderReconstruct

/-! The current Reader timing contains the entire live queue when the moving scale and shared aperture are fixed, even on unrelated western tapes. In particular simultaneous use of one such opening cannot convey opposite generated bits. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Collision
open Rotor.Front.Pair.Compass

def scale (c : Clock) (i : Nat) := c.P*2^(3*i+1)

def count (c : Clock) (i : Nat) (v : Word) :=
  Queue.body v/2+2+TrackChime.Cycle.count c (3*i)+70*c.distance (3*i+1)

theorem positive (c : Clock) (i : Nat) : 0<scale c i :=
  Nat.mul_pos c.positive (Nat.two_pow_pos _)

variable {p q : CTS.Program} {w v : Word} {c z : Clock} {i j : Nat}

theorem arithmetic (c : Clock) (h : Reader.Live p w) (i : Nat) :
    Reader.tick c p w i=scale c i*count c i (HiddenTile.Ivy.Fifo.line p w i) :=
  Reader.factor c h i

/-- Same interval, launch time and site force equal live queues. -/
theorem synchronized (h : Reader.Live p w) (g : Reader.Live q v)
    (d : c.d=z.d)
    (e : scale c i=scale z j) (t : Reader.tick c p w i=Reader.tick z q v j)
    (k : Reader.pin c p w i=Reader.pin z q v j) :
    HiddenTile.Ivy.Fifo.line p w i=HiddenTile.Ivy.Fifo.line q v j := by
  rw [←Reader.Leak.recover c h i,←Reader.Leak.recover z g j]
  unfold Reader.Leak.queue Reader.reduced Reader.ratio
  unfold scale at e
  rw [d,t,k,e]

theorem shared {α : Type} (s : Service α) (a b : α) (i : Nat)
    (e : s.period a=s.period b)
    (t : Reader.tick (s.clock a) s.source (s.payload a) i=
      Reader.tick (s.clock b) s.source (s.payload b) i)
    (k : Reader.pin (s.clock a) s.source (s.payload a) i=
      Reader.pin (s.clock b) s.source (s.payload b) i) :
    HiddenTile.Ivy.Fifo.line s.source (s.payload a) i=HiddenTile.Ivy.Fifo.line s.source (s.payload b) i := by
  have z : scale (s.clock a) i=scale (s.clock b) i :=
    congrArg (· *2^(3*i+1)) e
  exact synchronized (c:=s.clock a) (z:=s.clock b) (s.ongoing a) (s.ongoing b) rfl
    z t k

end Collision

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
