import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestPipe

/-!
An ordinary row with fixed exteriors. The generated high-phase
letter undergoes a timed signed test, then any list of two-input
gates. A final command arms or suppresses the second carrier.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Ruler (frame)
open Carrier (ray)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open Rule30.Transit.West
set_option maxHeartbeats 2800000
set_option maxRecDepth 5200
set_option Elab.async false

def stream (P w : Word) (f : Reel.Mask) (j : Nat) (u : ListOf) (m : Nat)
    (v : Script) (a : Bool) :=
  pipe (Meter.origin P w f j) (Guard.startTime P w) m u v a

structure Passage (x : Row) (u : ListOf) (v : Script) (a b : Bool) (n r : Nat) (p : Int) :
    Prop where
  born : r<n
  mark : Rule30.run x r p=b
  blank : ∃j,Pulse.Blank x j
  phase : 4∣n
  gate : Piped x n v a (Guard.test u b)

variable {P w : Word} {x : Row} {m n r : Nat} {u : ListOf} {v : Script} {a b : Bool} {p : Int}

theorem Passage.branch (h : Passage x u v a b n r p) :
    Fan x (endAt n v) a (Gates.result v (Guard.test u b)) := h.gate.fan h.phase

theorem Passage.west (h : Passage x u v a b n r p) (i : Int)
    (l : i≤ -(↑(28*(n+endAt n v):Nat):Int)) : x i=Carrier.background i := h.gate.tail _ l

theorem runStream (w : Word) (f : Reel.Mask) (j : Nat) (g : P[0]?=some true)
    (s : safe u) (l : 0<m) (v : Script) (a : Bool) :
    Passage (stream P w f j u m v a) u v a (Tap.signal w j)
      (date (Guard.startTime P w) m u.length) (Guard.age w) (point P w u m) := by
  let T := Guard.startTime P w
  let D := Reel.echo P (Pass.depth w) f
  let z := Bank.probe P (Pass.depth w) (P.length+1) 0
  obtain ⟨d,o⟩ := Tap.accepted w j
  have h := Bank.selected (D:=D) (w:=w) d o g
  have e : Pulse.Blank (Meter.origin P w f j) (↑(Bank.eastSize P w (Pass.depth w) (P.length+1))) := (Axle.exterior (D:=D) (w:=w) (Tap.position w j) d o g).2
  have q := supply (Meter.origin P w f j) T m u v a
  obtain ⟨t,fed⟩ := dispatch h.boot (s _) l v a
  have er := h.early
  have site : 0≤z+6 := by have f := h.place;unfold z;exact Int.add_nonneg f (by omega)
  have bound := Guard.ahead T m u.length
  refine ⟨?_,?_,?_,t,fed⟩
  · unfold date
    exact Nat.lt_of_le_of_lt er (by change T<epoch T m u.length+144;omega)
  · have raw := q.front (Guard.age w) (z+6) site
    rw [home,focus,view,frame,show -(shift T m u.length)+(z+6)+↑(Guard.age w)=
        Guard.pin z (Guard.age w) (shift T m u.length) by unfold Guard.pin;omega] at raw
    exact raw.trans h.raw
  refine ⟨↑(Bank.eastSize P w (Pass.depth w) (P.length+1))-shift T m u.length,?_⟩
  intro i hi
  have b0 := q (i+shift T m u.length) (by omega)
  rw [home,view,show -(shift T m u.length)+(i+shift T m u.length)=i by omega] at b0
  exact b0.trans (e _ (by omega))

namespace Fixed

def fork (x k : Nat) (u : ListOf) (m : Nat) (v : Script) (a : Bool) :=
  stream Track.Fixed.P (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin u m v a

theorem branch (x k : Nat) (s : safe u) (l : 0<m) (v : Script) (a : Bool) :
    let w := Tap.Fixed.word x k
    Passage (fork x k u m v a) u v a (Tap.Fixed.stepBit x k)
      (contact x k u m) (Guard.age w) (point Track.Fixed.P w u m) :=
  runStream (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control) s l v a

end Fixed
end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
