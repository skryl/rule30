import Rule30.DoubleRelayBobbinTrackPostReaderModulo
import Rule30.DoubleRelayBobbinTrackPostReaderAll

/-! The raw receipt time plus one exponent recovers the full queue on every Dovetail flight using a power-of-two period. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Leak
open Dovetail (Service Tile)

def decode (r R : Nat) :=
  unpack (parse (turns r R - 70*(origin r R-span r R-126)))

variable {α : Type} (s : Service α) (a : α) (t : Tile) (n p : Nat)
local notation "C" => t.clock s a
local notation "D" => t.order s a n
local notation "I" => Resume.Record.rank (t.order s a n)
local notation "J" => (3*Resume.Record.rank (t.order s a n)+1)
local notation "W" => s.payload a
local notation "U" => Clock.distance (t.clock s a) (3*Resume.Record.rank (t.order s a n)+1)

theorem size (g : s.period a=2^p) :
    U+126≤4*2^(p+J) := by
  have lo := t.lower s a J
  have high := t.boundary s a n
  change t.stop+1000+(W).length+n≤I at high
  have q : J<2^J := Nat.lt_two_pow_self
  have z : 2^J≤2^(p+J) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [g,←Nat.pow_add,Clock.tap,show (C).d=38 from rfl,Tile.edge] at lo
  omega

theorem dateFactor (g : s.period a=2^p) :
    ∃q,(D).date=2^(p+J)*q := by
  have e : (C).P=2^p := g
  refine ⟨body (Fifo.line s.source W I)/2+2+TrackChime.Cycle.count C (3*I)+70*U,?_⟩
  change tick C s.source W I=_
  rw [factor _ (s.ongoing a),e,Nat.pow_add 2 p]

theorem distance : (U+126)+(D).hops=(D).date := by
  have e := t.site s a n
  change (C).tap J+↑(D).date=(164:Int)+↑(D).hops at e
  rw [Clock.tap,show (C).d=38 from rfl] at e
  omega

theorem launch (g : s.period a=2^p) :
    origin (p+J) (D).receipt=(D).date ∧ span (p+J) (D).receipt=(D).hops := by
  obtain ⟨q,z⟩ := dateFactor s a t n p g
  have k := extract ((distance s a t n).trans z) (size s a t n p g)
    (R:=(D).receipt) (by rw [Resume.Record.receipt,z])
  exact ⟨k.2.1.trans z.symm,k.2.2⟩

theorem restore (g : s.period a=2^p) :
    decode (p+J) (D).receipt=Fifo.line s.source W I := by
  have h := launch s a t n p g
  have e : (C).P=2^p := g
  have v : ratio (C).P I (D).date=turns (p+J) (D).receipt := by
    rw [ratio,e,←Nat.pow_add,←h.1,origin,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  have b := distance s a t n
  have z := recover C (s.ongoing a) I
  change queue (C).P (C).d I (D).date (pin C s.source W I)=_ at z
  rw [queue,reduced,v,t.site s a n,show (C).d=38 from rfl,Resume.Record.site,Post.here] at z
  rw [decode,h.1,h.2]
  rw [show ((38:Int)+↑(D).date-(164+↑(D).hops)).toNat=(D).date-(D).hops-126 by omega] at z
  exact z

end Leak

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
