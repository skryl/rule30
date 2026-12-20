import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteResolveTrial

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A fixed-width table on the complete first-symbol alphabet. The
three classes are exactly 0, 1 and ≥2 of the tally register.
Every one of the eight Boolean functions has the same physical
footprint, the same output date and the same continuation port.
-/

namespace Field.Write.Decision
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d pol z : Bool}


inductive Shape where
  | zero | one | many
  deriving DecidableEq, Repr

inductive Key where
  | off | zero | one | many
  deriving DecidableEq, Repr

abbrev Table := Shape → Bool
def shape (c z : Bool) : Shape := if z then (if c then .one else .zero) else .many
def classify (q : Nat) : Shape := if q=0 then .zero else if q=1 then .one else .many

theorem classified (i : Nat) (c : Bool) : shape c (i==0)=classify (2*i+c.toNat) := by
  by_cases e : i=0
  · subst i;cases c <;> rfl
  simp [shape,classify,e,show 2*i+c.toNat≠0 by omega,show 2*i+c.toNat≠1 by omega]

def choose : Key → Shape → Bool
  | .off,_ => false
  | .zero,v => decide (v=Shape.zero)
  | .one,v => decide (v=Shape.one)
  | .many,v => decide (v=Shape.many)

def encode (f : Table) : Key × Bool :=
  match f .zero, f .one, f .many with
  | false,false,false => (.off,false)
  | false,false,true => (.many,false)
  | false,true,false => (.one,false)
  | false,true,true => (.zero,true)
  | true,false,false => (.zero,false)
  | true,false,true => (.one,true)
  | true,true,false => (.many,true)
  | true,true,true => (.off,true)

theorem encoded (f : Table) (v : Shape) :
    (choose (encode f).1 v ^^ (encode f).2)=f v := by
  unfold encode
  cases v <;> cases f .zero <;> cases f .one <;> cases f .many <;> rfl

def low : Key → Nat
  | .off => 0x1696
  | .zero => 0x1da6
  | .one => 0x165c
  | .many => 0x3a47

def high : Key → Bool → Nat
  | .off,b => if b then 0xd045 else 0xbf28
  | .zero,b => if b then 0x1d11 else 0x12640
  | .one,b => if b then 0xd589 else 0xb262
  | .many,b => if b then 0x138c9 else 0x6c86

def prior (k : Key) (b : Bool) := (digits (match k with
  | .off | .one => if b then "1220122012201220" else "1212121212201220"
  | .zero => if b then "0020202020201220" else "2200020202001220"
  | .many => if b then "2202121212201220" else "0212212122001220")).reverse

def material (k : Key) (b : Bool) (s : Tape) :=
  Rec.concat (low k).testBit 14
    (Rec.concat (high k b).testBit 17 (Repeat.unscan (prior k b) (Resolve.receiver s)))
def load (f : Table) (s : Tape) := material (encode f).1 (encode f).2 s

def lead (k : Key) (v : Shape) := (digits (match k with
  | .off => "1212212121221200"
  | .zero => if v=Shape.zero then "1221212202021201" else "1221212202021200"
  | .one => if v=Shape.one then "1212120021221201" else "1212120021221200"
  | .many => if v=Shape.many then "2012122012121201" else "2012122012121200")).reverse

def rest (k : Key) (v : Shape) := digits (match k,v with
  | .off,.zero => "21222"
  | .zero,.one | .zero,.many => "21222"
  | .one,.one => "212200"
  | .one,.many => "2120"
  | _,_ => "2121")

def first (k : Key) (v : Shape) := (lead k v).reverse++rest k v

end Field.Write.Decision

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
