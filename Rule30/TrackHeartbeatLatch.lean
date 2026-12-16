import Rule30.TrackHeartbeatControls
import Rule30.DoubleRelayBobbinTrackLatchFixed
import Rule30.DoubleRelayBobbinTrackLatchScript

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! The recurring Latch compilers use different programs and
an indefinitely running tape. Their live controls still supply
arbitrarily late starting ages in both physical encodings. -/

open Copper.GuardForever (away start counter small quiet_ge queue_ge)
open DoubleRelay.Bobbin
open Track.Latch
open Rotor.Front.Pair.Compass hiding after bit
open Copper.GuardSuffix (queue)

theorem padded {α : Type} (a : Track.Alphabet α) (c : Track.Controller α) (w : List α) :
    w.length≤(input a c w).length := by
  rw [input_length]
  exact Nat.le_trans (Copper.GuardForever.alphabet (enlarge a) c w) (Nat.le_add_left _ _)

theorem fixedWord (n : Nat) : n≤(Fixed.word away (start n)).length :=
  Nat.le_trans (counter n) (Nat.le_trans (small (Universal.initial away (start n)))
    (padded Fixed.alphabet Fixed.controller _))

theorem scriptWord (n : Nat) : n≤(Track.Latch.Script.word away (start n)).length := by
  apply Nat.le_trans _ (padded Track.Latch.Script.alphabet Track.Latch.Script.controller
    (Track.Latch.Script.cells away (start n)))
  rw [Track.Latch.Script.cells,DoubleRelay.Bobbin.Script.cells,DoubleRelay.Bobbin.Script.Deck.length_input]
  have h : n<2^n := Nat.lt_two_pow_self
  change n≤2*(2^n+2^0+2^0+(DoubleRelay.Bobbin.Script.tape away).length)+1
  omega

def latchQueue := assemble (queue Fixed.program) (@Fixed.tape) fun n =>
  Nat.le_trans (fixedWord n) (queue_ge _ _)

def scriptQueue := assemble (queue Track.Latch.Script.program) (@Track.Latch.Script.tape) fun n =>
  Nat.le_trans (scriptWord n) (queue_ge _ _)

def latchQuiet := quiet (@Fixed.tape) fun n =>
  Nat.le_trans (fixedWord n) (quiet_ge _)

def scriptQuiet := quiet (@Track.Latch.Script.tape) fun n =>
  Nat.le_trans (scriptWord n) (quiet_ge _)

theorem latchQueueEdge : latchQueue.HasEdge := ⟨0,(Queue.panel Fixed.program).e.start⟩

theorem scriptQueueEdge : scriptQueue.HasEdge :=
  ⟨0,(Queue.panel Track.Latch.Script.program).e.start⟩

theorem latchQuietEdge : latchQuiet.HasEdge := ⟨-1,pairEdge⟩
theorem scriptQuietEdge : scriptQuiet.HasEdge := ⟨-1,pairEdge⟩

end Rule30.TrackHeartbeat
