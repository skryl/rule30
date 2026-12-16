import Rule30.DoubleRelayBobbinTrackPostBellReport
import Rule30.DoubleRelayBobbinTrackPostReaderReceipt

/-! Retiming a dispatch by whole turns on the recovered ray makes every arrival agree modulo the station cycle. -/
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
variable {α : Type} (s : Service α) (a : α) (t : Tile) (n : Nat)
local notation "C" => t.clock s a
local notation "D" => t.order s a n
local notation "I" => Record.rank (t.order s a n)
local notation "W" => s.payload a
local notation "P" => s.period a
local notation "L" => exponent s.source (s.payload a)
local notation "J" => (3*Record.rank (t.order s a n)+1)
local notation "U" => Clock.distance (t.clock s a) (3*Record.rank (t.order s a n)+1)
local notation "B" => heads s.source (s.payload a) (Record.rank (t.order s a n))

def cycles := Bell.adjust (L+3*I) ((D).receipt/4)
def delay := P * (2^(3*I+2)*cycles s a t n)
def order : Record := ⟨I,(D).date+delay s a t n,(D).hops+delay s a t n,0⟩
local notation "Y" => order s a t n

theorem shifted : (Y).site=(C).tap J+↑(Y).date := by
  have e := t.site s a n
  change (C).tap J+↑(D).date=(164:Int)+↑(D).hops at e
  unfold order Record.site Post.here
  dsimp only;omega

theorem positive : 0<(Y).hops :=
  Nat.lt_of_lt_of_le (t.hops s a n) (Nat.le_add_right ..)

theorem value : run (C).x (Y).date (Y).site=B := by
  let z := launch (3*I) (Fifo.line s.source W I)+skip (3*I) false+Resume.wait C (3*I)
  have e : (D).date=(C).P*z := date C (s.ongoing a) I
  have f : (Y).date=(C).P*(z+2^(3*I+2)*cycles s a t n) := by
    rw [Nat.mul_add _ z,←e];rfl
  have q := t.emitted s a n
  rw [←t.site s a n] at q
  have k : (C).row z ((C).tap J)=B := by
    change run (C).x (D).date ((C).tap J+↑(D).date)=_ at q
    rw [e] at q;exact q
  rw [shifted,f]
  exact ((C).periodic z (3*I+2) (cycles s a t n) _ ((C).decrease J)).trans k

theorem lock (l i u k : Nat) (h : 4∣u) :
    let e := 2^l*(2^(3*i+2)*Bell.adjust (l+3*i) ((u+64360*k)/4))
    (u+e+64360*(k+e)+482)%85180=482 := by
  have q : 2^l*(2^(3*i+2)*Bell.adjust (l+3*i) ((u+64360*k)/4)) =
      4*2^(l+3*i)*Bell.adjust (l+3*i) ((u+64360*k)/4) := by
    rw [Nat.pow_add _ _ 2,Nat.pow_add _ l,show 2^2=4 from rfl]
    rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm 4]
  have w := Bell.aligned (l+3*i) (u+64360*k) (by omega)
  rw [←q] at w
  dsimp only;omega

theorem fourth (g : P=2^L) : 4∣(D).date := by
  obtain ⟨u,h⟩ := Leak.dateFactor s a t n L g
  rw [h]
  have f : 2≤L+J := by unfold exponent;omega
  have d : 4∣2^(L+J) := Nat.pow_dvd_pow 2 f
  exact Nat.dvd_mul_right_of_dvd d u

theorem phase (g : P=2^L) : (Y).landing%85180=482 := by
  dsimp only [Record.landing,Record.receipt,order,delay,cycles]
  rw [g]
  exact lock L I (D).date (D).hops (fourth s a t n g)

end Chord

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
