import Rule30.CopperSoloStream

/-! Only the fixed column zero is observed at offsets 0, 5 and 7 of each aligned return. Hamming weight one marks idle. The remaining word 110 marks the two selected interval residues. -/
namespace Rule30.Copper.Solo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

open HiddenTile.Holly (width data batch)
open Packet (evolve)
open Plan.Packed (join)

inductive Mark
  | idle
  | cold
  | hot
deriving DecidableEq, Repr

def classify (a b c : Bool) : Mark :=
  if a.toNat+b.toNat+c.toNat=1 then .idle else if a && b && !c then .hot else .cold

def output (x : Row) := classify (x 0) (run x 5 0) (run x 7 0)
def symbol (n : Nat) : Mark := if n=7 then .idle else if 5≤n then .hot else .cold

set_option maxHeartbeats 3000000 in
private theorem truth (m : Meter.Slot) (p : Bool) :
    let a := join 1 19 (Meter.code p) (data (Meter.phase m))
    classify (a.testBit 19) ((evolve a 5).testBit 14) ((evolve a 7).testBit 12)=
      symbol (if p then 524288*m.val%7 else 7) := by decide +revert +kernel

theorem column {x : Row} {m : Meter.Slot} (h : Meter.Ready x m) (p : Bool) :
    output (Meter.setPin x p)=symbol (if p then 524288*m.val%7 else 7) := by
  let z := batch (List.replicate 4 327684)
    (Meter.payload 0 (Meter.guide Meter.middle (Meter.last Meter.stock)))
  have a : Meter.inline x z (Meter.phase m) := h.installed
  have w : 8≤HiddenTile.Holly.width (Meter.phase m) := (by decide : ∀u : Meter.Slot,8≤HiddenTile.Holly.width (Meter.phase u)) m
  have r := (Meter.received a p).append (Meter.wordHeld a p)
  have b := r.after (m:=15) 5 (by omega)
  have c := r.after (m:=13) 7 (by omega)
  unfold output
  exact (congr (congr (congrArg classify (r 19 (by omega)).symm) (b 14 (by decide)).symm)
    (c 12 (by decide)).symm).trans (truth m p)

def observations (x : Row) (u : Nat → Bool) (n : Nat) :=
  output (Meter.setPin (rounds x u n) (u n))

variable {x : Row} {u : Nat → Bool} {D : Nat → Nat}

theorem sight (h : Meter.Ready x (Meter.slot 0)) (u : Nat → Bool) (n : Nat) :
    observations x u n=symbol (Track.Latch.Bell.stream x u n) := by
  obtain ⟨m,g⟩ := Track.Latch.Bell.ready h u n
  rw [observations,column g,Track.Latch.Bell.stream,Track.Latch.Bell.read g]

theorem idle (h : Meter.Ready x (Meter.slot 0)) (z : u i=false) :
    observations x u i=.idle := by
  rw [sight h,Track.Latch.Bell.idle h z]
  rfl

theorem observed (s : Meter.Schedule D) (h : Meter.Ready x (Meter.slot 0)) (i : Nat) :
    observations x (pin D) (epoch D (i+1))=
      if 5≤TrackClock.gap D i%7 then .hot else .cold := by
  rw [sight h,Track.Latch.Bell.information s h,Track.Latch.Bell.digit,symbol,
    if_neg (by omega)]
  rfl

end Rule30.Copper.Solo
