import Rule30.DoubleRelayBobbinTrackLatch

/-! A marker retained at the right edge during each selected sweep. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)

def Last (P v : Word) : Prop :=
  ∀ n, ((machine P).state (false,v) n).1=true →
    ((machine P).state (false,v) n).2.getLast?=some true

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
