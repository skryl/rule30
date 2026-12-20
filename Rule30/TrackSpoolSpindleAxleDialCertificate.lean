import Rule30.TrackSpoolSpindleAxleDial

/-!
The two stocks implement permutations of three states. They have
a common control site at age 172. The leading 168 ticks and the
post-edit continuation are independently kernel checked.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Packet (Has trit evolve agree)
open Weighted (Q seam chunk verifyWidth)
open HiddenTile.Cascade (change)
set_option maxHeartbeats 2700000
set_option maxRecDepth 11000

def word (d : Bool) : Nat :=
  if d then
    0x7101c407101c43f1c407101c43f1c407101c40710fc7101c40710fc710fc710fc710fc7101c40710fc710fc710
  else
    0x7101c40710fc7101c43f1c40710fc710fc7101c43f1c40710fc710fc7101c407101c407101c40710fc710fc710

def swap (d : Bool) : Q → Q
  | 0 => if d then 1 else 0
  | 1 => 2
  | 2 => if d then 0 else 1

def piece : Bool → Q → Nat × Nat
  | false,0 => (131,0x361c407101c407101c40710fc710fc710)
  | false,1 => (142,0x23780bc07101c407101c40710fc710fc710)
  | false,2 => (142,0x3b7401c407101c407101c40710fc710fc710)
  | true,0 => (136,0x8198710fc710fc7101c40710fc710fc710)
  | true,1 => (140,0x5def9210fc710fc7101c40710fc710fc710)
  | true,2 => (131,0x180740fc710fc7101c40710fc710fc710)

def mix (a : Nat) (n b : Nat) := Plan.Packed.join 1 n a b
def stock (r : Fin 3) (d : Bool) := mix (seam r) 24 (word d)
def seed (r : Fin 3) (d : Bool) (q : Q) :=
  mix (seam r) 24 (mix (word d) 362 (trit.state q))

theorem usable : ∀r d,
    agree 362 (evolve (stock r d) 12) (stock r d)=true ∧
    agree 24 ((stock r d) >>> 362) (seam 0)=true ∧ (word d).testBit 82=d := by
  decide +kernel

theorem first : ∀r d q,verifyWidth (piece d q).1 (seam r) (piece d q).2 402 (seed r d q) 14=true := by
  decide +kernel

theorem plain : ∀r d q,Weighted.verify (seam r) (trit.state (swap d q)) 402 (seed r d q) 20=true := by
  decide +kernel

def at171 (r : Fin 3) (d : Bool) (q : Q) :=
  chunk (24+(piece d q).1) (mix (seam r) 24 (piece d q).2) 1

def at172 (r : Fin 3) (d : Bool) (q : Q) := evolve (at171 r d q).2 1

def at180 (r : Fin 3) (d : Bool) (q : Q) (b : Bool) :=
  chunk ((at171 r d q).1-6) (evolve (change (at172 r d q) 137 b) 2) 2

theorem last : ∀r d q,
    140≤(at171 r d q).1 ∧ (at172 r d q).testBit 137=d ∧
    let b := !d
    24≤(at180 r d q b).1 ∧ agree 24 (at180 r d q b).2 (seam r)=true ∧
      Weighted.verify (seam r) (trit.state (swap b q)) (at180 r d q b).1 (at180 r d q b).2 5=true := by
  decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial
