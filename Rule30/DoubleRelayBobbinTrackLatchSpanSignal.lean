import Rule30.DoubleRelayBobbinTrackLatchBellGap
import Rule30.TrackOriginMeter
import Rule30.TrackTripletMatch

/-! Give each X high sixteen trailing zeros. Neither the phase at any
old command nor the order of the high events changes. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Span
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur
set_option Elab.async false

def extra (i : Nat) (b : Bool) := if b=true ∧ i%4<2 then 16 else 0

def stretch (i : Nat) : Word → Word
  | [] => []
  | b::w => b::(Z (extra i b) ++ stretch (i+1) w)

def program (P : Word) : CTS.Program :=
  { table P with rules := fun q => stretch 0 ((table P).rules q) }

def tape (v : Word) := stretch 0 (Weave.input v)

def samples (P v : Word) (lit : Bool) (i : Nat) :=
  let p := program P
  let w := tape v
  if lit then run ((TrackOrigin.literal p).row w) (TrackOrigin.dates p w i)
    (TrackOrigin.site p w.length (TrackOrigin.source p w) i+↑(TrackOrigin.age p w))
  else Walker.signal p w.length ((Queue.code p).row w) i

def arrival (P v : Word) (lit : Bool) (d i : Nat) :=
  d + if lit then TrackOrigin.dates (program P) (tape v) i
  else TrackClock.strobes (program P) (tape v) i

def pulses (P v : Word) (lit : Bool) (d t : Nat) :=
  ∃i,samples P v lit i=true ∧ arrival P v lit d i=t

def locked (f : Nat → Prop) :=
  ∃a b c,TrackTriplet.close f a b c ∧ a%7=5 ∧ b%7=5 ∧ c%7=5

end Rule30.DoubleRelay.Bobbin.Track.Latch.Span
