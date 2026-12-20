import Rule30.TrackSpoolSpindleAxleDial

/-!
Two pairs of stocks implement permutations of three states. The first
pair exposes a direct selector at age 172. The other stores the literal
at the same site at age 168, then writes the XOR of that literal and a
predicate of the incoming trit. Both cells steer the rest of the flight.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Packet (Has trit evolve agree)
open Weighted (Q seam chunk verifyWidth)
open HiddenTile.Cascade (change)
set_option maxHeartbeats 4000000
set_option maxRecDepth 11000

def word : Bool → Bool → Nat
  | false,false =>
    0x7101c40710fc7101c43f1c40710fc710fc7101c43f1c40710fc710fc7101c407101c407101c40710fc710fc710
  | false,true =>
    0x7101c407101c43f1c407101c43f1c407101c40710fc7101c40710fc710fc710fc710fc7101c40710fc710fc710
  | true,false =>
    0x7101c407101c407101c43f1c407101c40710fc7101c40710fc710fc710fc710fc7101c40710fc710fc710fc710
  | true,true =>
    0x7101c40710fc7101c43f1c40710fc710fc7101c43f1c40710fc7101c40710fc7101c407101c40710fc710fc710

def swap (d : Bool) : Q → Q
  | 0 => if d then 1 else 0
  | 1 => 2
  | 2 => if d then 0 else 1

def turn (u d : Bool) (q : Q) := swap (u ^^ d) q
def pin (u d : Bool) (q : Q) := d ^^ (u && decide (q=2))
def origin (u : Bool) : Nat := if u then 113 else 82
def gap (u : Bool) : Nat := if u then 2 else 1
def age (u : Bool) := 171+gap u
def rest (u : Bool) := 69-gap u

def piece : Bool → Bool → Q → Nat × Nat
  | false,false,0 => (131,0x361c407101c407101c40710fc710fc710)
  | false,false,1 => (142,0x23780bc07101c407101c40710fc710fc710)
  | false,false,2 => (142,0x3b7401c407101c407101c40710fc710fc710)
  | false,true,0 => (136,0x8198710fc710fc7101c40710fc710fc710)
  | false,true,1 => (140,0x5def9210fc710fc7101c40710fc710fc710)
  | false,true,2 => (131,0x180740fc710fc7101c40710fc710fc710)
  | true,false,0 => (138,0x10f28710fc7101c40710fc710fc710fc710)
  | true,false,1 => (139,0x166f9210fc7101c40710fc710fc710fc710)
  | true,false,2 => (133,0x1c1d490fc7101c40710fc710fc710fc710)
  | true,true,0 => (132,0xa210fc7101c407101c40710fc710fc710)
  | true,true,1 => (141,0x95b876fc7101c407101c40710fc710fc710)
  | true,true,2 => (144,0x19c74f0fc7101c407101c40710fc710fc710)

def mix (a : Nat) (n b : Nat) := Plan.Packed.join 1 n a b
def stock (r : Fin 3) (u d : Bool) := mix (seam r) 24 (word u d)
def seed (r : Fin 3) (u d : Bool) (q : Q) :=
  mix (seam r) 24 (mix (word u d) 362 (trit.state q))

theorem usable : ∀r u d,
    agree 362 (evolve (stock r u d) 12) (stock r u d)=true ∧
    agree 24 ((stock r u d) >>> 362) (seam 0)=true ∧
    (word u d).testBit (origin u)=d := by
  decide +kernel

theorem first : ∀r u d q,verifyWidth (piece u d q).1 (seam r)
    (piece u d q).2 402 (seed r u d q) 14=true := by
  decide +kernel

theorem stored : ∀d q,113<(piece true d q).1 ∧ (piece true d q).2.testBit 113=d := by
  decide +kernel

theorem plain : ∀r u d q,Weighted.verify (seam r)
    (trit.state (turn u d q)) 402 (seed r u d q) 20=true := by
  decide +kernel

def at171 (r : Fin 3) (u d : Bool) (q : Q) :=
  chunk (24+(piece u d q).1) (mix (seam r) 24 (piece u d q).2) 1

def shown (r : Fin 3) (u d : Bool) (q : Q) := evolve (at171 r u d q).2 (gap u)
def at180 (r : Fin 3) (u d : Bool) (q : Q) :=
  chunk ((at171 r u d q).1-6)
    (evolve (change (shown r u d q) 137 (pin u (!d) q)) (3-gap u)) 2

theorem last : ∀r u d q,
    142≤(at171 r u d q).1 ∧ (shown r u d q).testBit 137=pin u d q ∧
    24≤(at180 r u d q).1 ∧ agree 24 (at180 r u d q).2 (seam r)=true ∧
    Weighted.verify (seam r) (trit.state (turn u (!d) q)) (at180 r u d q).1
      (at180 r u d q).2 5=true := by
  decide +kernel

end Rule30.TrackSpool.Spindle.Axle.Dial
