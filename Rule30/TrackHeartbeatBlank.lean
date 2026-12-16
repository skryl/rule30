import Rule30.TrackHeartbeatEdge

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Each of the six installations has a leftmost black cell
in its reference row. Only this row needs a witness. -/

open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass

def Family.HasEdge (L : Family) := ∃z,Center.Edge L.seed z

theorem fixedQueueEdge : fixedQueue.HasEdge :=
  ⟨0,(Queue.panel Track.Fixed.source).e.start⟩

theorem twinQueueEdge : twinQueue.HasEdge :=
  ⟨0,(Queue.panel Track.Twin.Fixed.program).e.start⟩

theorem fixedSpanEdge : fixedSpan.HasEdge :=
  ⟨0,(TrackSignal.Span.train Track.Fixed.P).start⟩

theorem twinSpanEdge : twinSpan.HasEdge :=
  ⟨0,(TrackSignal.Span.train Track.Twin.Fixed.P).start⟩

theorem pairEdge : Center.Edge TrackBeacon.pair (-1) := by
  simpa [Center.Edge,run] using TrackBeacon.edge 0

theorem fixedQuietEdge : fixedQuiet.HasEdge := ⟨-1,pairEdge⟩
theorem twinQuietEdge : twinQuiet.HasEdge := ⟨-1,pairEdge⟩

end Rule30.TrackHeartbeat
