import Rule30.DoubleRelayBobbinTrackLatchSpanStep

/-! Insert a silent prefix on the X highs and a silent suffix on the Y
highs. Both lengths are multiples of eight, preserving command phase. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur
set_option Elab.async false

def Tuned (P : Word) := P.length%7=3

def pre (i : Nat) (b : Bool) := if b=true ∧ i%4<2 then 16 else 0
def post (i : Nat) (b : Bool) := if b=true ∧ 2≤i%4 then 8 else 0

def stretch (i : Nat) : Word → Word
  | [] => []
  | b::w => Z (pre i b) ++ (b::(Z (post i b) ++ stretch (i+1) w))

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

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo
