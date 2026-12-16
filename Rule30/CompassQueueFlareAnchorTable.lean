import Rule30.CompassQueueFlareAnchorPacket

/-! One key uses exactly four fixed data sites and whether the two latest samples at the alarm site are both high. The first command starts with the previous sample set low. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Center (word_bit)
open Center.Reverse (word short)
open Drift.Scan.Switch (field)

def decode : Nat → Cfg
  | 15 => Duet.start false true
  | 16 => Duet.singleton true
  | 14 => Duet.start false false
  | 18 | 13 => Duet.singleton false
  | 10 => Duet.start true false
  | 26 => Drift.Scan.high [false,false]
  | 11 => Duet.start true true
  | 24 => Drift.Scan.high [true,false]
  | 27 => Drift.Scan.low [false,false,true]
  | 28 => Drift.Scan.high [false,true]
  | 5 => Drift.Scan.low [true]
  | 30 => Drift.Scan.low [false]
  | 6 => Drift.Scan.high []
  | _ => Drift.Scan.low []

def wait : Nat → Nat
  | 16 => 10
  | 26 => 2
  | _ => 1

def stamp (a b : Bool) (j : Nat) :=
  if a then if b then j else if j<2 then j else j+1
  else if b then 11*(j/2)+j%2 else j

def count (a b : Bool) := if a || !b then Duet.commands a b else 1
def twice (f : Nat → Bool) (t : Nat) := decide (0<t) && f (t-1) && f t
def key (x : Row) (q t : Nat) :=
  panel (run x t) q+16*(twice (trace x 2) t).toNat
def reading (x : Row) (q : Nat) (a b : Bool) (j : Nat) :=
  key (load x q a b) q (stamp a b j)
def sample (x : Row) (q : Nat) (a b : Bool) (j : Nat) := decode (reading x q a b j)

def token (z : Nat) (a b : Bool) (j : Nat) :=
  let t := stamp a b j
  extracted (data a b z) t+16*(twice beat t).toNat

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem table : ∀z : Fin 1024,(Flare.shield 9).testBit (z.val%512)=true →
    ∀a b : Bool,∀j : Fin (count a b+1),
    let k := token z.val a b j.val
    stamp a b j.val≤6 ∧ stamp a b j.val<due 0 b ∧
    Duet.Matches (decode k) (Drift.source a b j.val) ∧
    ((Drift.source a b j.val).tape≠[] → stamp a b (j.val+1)=stamp a b j.val+wait k) := by
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor
