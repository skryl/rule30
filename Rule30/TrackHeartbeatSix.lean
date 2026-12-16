import Rule30.TrackHeartbeatFamily
import Rule30.CopperGuardSuffixTrack

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Six applications. Use Family.reduces for any bounded local
detector with a quiet heartbeat, or Family.missed for a period test. -/

open DoubleRelay.Bobbin
open Copper.GuardForever
open Copper.GuardSuffix (Input Layout queue span)
open HiddenTile.Ivy.Fifo (Word)

def assemble (L : Layout) (w : Input) (g : ∀m,m≤L.clock (w away (start m))) : Family where
  seed := L.seed
  row q s := L.code.row (w q s)
  age q s := L.clock (w q s)
  same q s := L.prepared (w q s)
  grows := g

def quiet (w : Input) (g : ∀m,m≤Track.Quiet.age 0 (w away (start m))) : Family where
  seed := TrackBeacon.pair
  row q s := Track.Quiet.board (w q s)
  age q s := Track.Quiet.age 0 (w q s)
  same q s := by
    change frame TrackBeacon.pair (1*Track.Quiet.age 0 (w q s))=_
    rw [Nat.one_mul]
  grows := g

def fixedQueue := assemble (queue Track.Fixed.source) (@Track.Fixed.input) fixed_queue
def twinQueue := assemble (queue Track.Twin.Fixed.program) (@Track.Twin.Fixed.seed) twin_queue
def fixedSpan := assemble (span Track.Fixed.P) (@Track.Fixed.input) fixed_span
def twinSpan := assemble (span Track.Twin.Fixed.P) (@Track.Twin.Fixed.seed) twin_span
def fixedQuiet := quiet (@Track.Fixed.input) fixed_quiet
def twinQuiet := quiet (@Track.Twin.Fixed.seed) twin_quiet

end Rule30.TrackHeartbeat
