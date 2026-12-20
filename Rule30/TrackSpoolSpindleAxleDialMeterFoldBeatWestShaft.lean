import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestGrowth

/-!
The first two free rays after the unarmed branch occur at
(44,132) on a low datum and at (51,139) on a high datum.
The adjacent 88-ray gap makes the second digit depend on the first.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Packet (Has)
open Carrier (ray)
set_option maxRecDepth 14000
set_option maxHeartbeats 4800000

def extend (p : Block) (q : Bool) : Block :=
  (p.1+1, Plan.Packed.join 1 p.1 p.2 q.toNat)

def inner (b : Bool) : Block :=
  if b then (36,0x11505103) else (29,0xed636e)

def outer (b q : Bool) : Block :=
  if b then
    (124,if q then 0x17eb07ab1bbfb6d7976627011505103 else 0x7b7efb6beb700f0ac80ffa011505103)
  else
    (117,if q then 0xc0a622a6a2024943c4ede60ed636e else 0x240824a0a4604669f0402c0ed636e)

def shaft (b q d : Bool) := extend (outer b q) d
def carry (b q d : Bool) := d ^^ (b == q)
abbrev covers (p r : Block) := r.1≤p.1 ∧ p.2%2^r.1=r.2

theorem formInner : ∀b,grow (8,cap b false) 56=inner b := by decide +kernel

theorem formOuter : ∀b q,grow (extend (inner b) q) 200=outer b q := by decide +kernel

theorem rotate : ∀b q d,covers (grow (shaft b q d) 4) (shaft b (!q) (carry b q d)) := by
  decide +kernel

variable {x : Row} {p r : Block}

theorem Known.extend (h : Known x p) : Known x (extend p (x (15+↑p.1))) := by
  have q : Has x (15+↑p.1) 1 (x (15+↑p.1)).toNat := by
    intro i l
    rw [show i=0 by omega,Nat.testBit_zero]
    simp;cases x (15+↑p.1)<;>decide
  exact Packet.Has.append h q

theorem Known.narrow (h : Known x p) (a : covers p r) : Known x r := by
  intro i l
  rw [←a.2,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact h i (Nat.lt_of_lt_of_le l a.1)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
