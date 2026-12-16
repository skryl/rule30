import Rule30.DoubleRelayBobbinTrackPostReaderChordAlign
import Rule30.PentaChorusBound

/-! Bound the retimed contact using only a common upper limit on rank, data and appendant width. -/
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
open Resume.Cost (duration depth width)
open Penta.Chorus (extent)

def threshold (p : CTS.Program) (i : Nat) :=
  i+(data p).length+Penta.Chorus.width p+100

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

local notation "Y" => order s a t n

variable {j : Nat} (g : s.period a=2^exponent s.source (s.payload a))
  (l : threshold s.source (t.order s a n).rank ≤ j)
include t n l

theorem shape : I≤j ∧ (W).length≤j ∧ (data s.source).length≤j ∧ Penta.Chorus.width s.source≤j := by
  have h := t.boundary s a n
  unfold threshold at l
  omega

theorem fits : (Fifo.line s.source W I).length ≤ Resume.Cost.width j j j := by
  obtain ⟨i,w,_,e⟩ := shape s a t n l
  have v := extent s.source W I
  have z := Nat.mul_le_mul e i
  have b : j*j≤j*(8*j+12) := Nat.mul_le_mul_left _ (by omega)
  unfold Resume.Cost.width;omega

include g

theorem scale : 2*P≤Resume.Cost.period j j := by
  obtain ⟨_,w,u,_⟩ := shape s a t n l
  rw [g,Resume.Cost.period,←Nat.pow_succ',←Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [exponent,power,TrackOrigin.tag,List.length_cons,List.length_append];omega

theorem distance : U ≤ depth j j j := by
  obtain ⟨i,_,_,_⟩ := shape s a t n l
  have h := t.lower s a J
  have y := t.boundary s a n
  have d := Nat.mul_le_mul (scale s a t n g l)
    (Nat.pow_le_pow_right (n:=2) (by decide) (show J≤3*j+1 by omega))
  rw [Nat.mul_assoc] at d
  rw [Clock.tap,show (C).d=38 from rfl,Tile.edge] at h
  unfold depth;omega

theorem nominal : (D).date ≤ duration j j j := by
  have i := (shape s a t n l).1
  have x := scale s a t n g l
  have w := fits s a t n l
  have h := (Rotor.Front.Pair.Compass.Queue.range (3*I) (Fifo.line s.source W I)).2
  have r : launch (3*I) (Fifo.line s.source W I)≤2^(3*j+3*Resume.Cost.width j j j) :=
    Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by unfold limit;omega))
  have e : skip (3*I) false≤skip (3*j) false := by
    rw [skip,skip,if_neg (by decide),if_neg (by decide)]
    have q := Nat.pow_le_pow_right (n:=2) (by decide) (show 3*I≤3*j by omega)
    simp only [Nat.pow_succ];omega
  change tick C s.source W I ≤ _
  rw [date _ (s.ongoing a),duration,Resume.wait,TrackChime.Cycle.pause,Resume.extra]
  have u : (C).P≤Resume.Cost.period j j := by change P≤_;omega
  refine Nat.mul_le_mul u (Nat.add_le_add (Nat.add_le_add r e) (Nat.add_le_add ?_ ?_))
  · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (by unfold TrackChime.Cycle.count;split <;> decide)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
    (Nat.mul_le_mul_left _ (distance s a t n g l))

theorem cost : (Y).landing≤Bell.bound j := by
  have i := (shape s a t n l).1
  have f := scale s a t n g l
  have e : delay s a t n ≤ Resume.Cost.period j j * (2^(3*j+2)*21295) :=
    Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.le_of_lt (Nat.mod_lt _ (by decide))))
  have h := nominal s a t n g l
  have q := Leak.distance s a t n
  unfold Record.landing Record.receipt order Bell.bound Bell.timeCap
  dsimp only;omega

end Chord

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
