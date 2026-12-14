import Rule30.QuickLibraryPulseDeckTrace

/-!
A stationary reader for a stream of pairs. Every card occupies
104 cells. A slot supplies two bits and uses the old control to
choose one. A probe consults the evolving word on the other side.
Both kinds pass through the same 78-cell clock at tick 26.
-/
namespace Rule30.Quick.Seven.Library.Pulse.Deck
open Packet Plan.Packed
open Watched.Control (Pair)

inductive Card where
  | slot (left right : Bool)
  | probe
  deriving DecidableEq, Repr

def Card.code : Card → Nat
  | .slot false false => 0x063f021f6e4abfbcf55309eea1
  | .slot false true  => 0x2664c9a35ae40a36c9902f00ee
  | .slot true false  => 0x9e786f515b6d507364bbd58803
  | .slot true true   => 0x06f8d18f3670a1fe1c4bc0bf6e
  | .probe            => 0x0bfad8d984ea69f4602e960837

def select (b l r : Bool) := if b then r else l

def Card.out (c : Card) (b d : Bool) : Bool :=
  match c with
  | .slot l r => select b l r
  | .probe => !b && d

def Card.input (c : Card) (w : Nat) := join 1 104 c.code w
def Card.next (c : Card) (w : Nat) := evolve (c.input w) 104
def sense (w : Nat) := (evolve (Card.probe.input w) 12).testBit 104

def tag (b : Bool) := if b then 0x555 else 0xaa1
def Reg (b : Bool) (w : Nat) := w%2^13=tag b

def clock := 0x278c7aa5d9d839cbde27

/-- The nine data cells beside the clock. -/
def Card.face (c : Card) (b d : Bool) : Nat :=
  match c with
  | .slot false false => if b then 0x0a1 else 0x021
  | .slot false true  => if b then 0x0d5 else 0x061
  | .slot true false  => if b then 0x1a1 else 0x105
  | .slot true true   => if b then 0x1ed else 0x155
  | .probe => if b then 0x0a1 else if d then 0x17d else 0x1a1

def Card.header (c : Card) (b d : Bool) := join 1 78 clock (c.face b d)

/-- Proposed clock rays, checked against every permitted input below. -/
def Card.rays : Card → Nat
  | .slot false false => 0x9999998d666666cc336eccec36e6363599663b35665633599b35
  | .slot false true => 0x9999998d666666cc336eccec36e6363599663b35665633599b96
  | .slot true false => 0x9999998d666666cc336eccec36e6363599663b356656335b33bb
  | .slot true true => 0x9999998d666666cc336eccec36e6363599663b35665633599b96
  | .probe => 0x9999998d666666cc336eccec36e6363599663b356656335b0363

def Card.front (c : Card) (i : Nat) := (c.rays >>> (2*i)) % 4
def Card.pair (c : Card) (i : Nat) : Pair :=
  ((c.front i).testBit 0,(c.front i).testBit 1)

def Card.guess (c : Card) (b : Bool) : List Nat :=
  (List.range 16).map (fun j => c.input (tag b + j*2^13))

def Card.pick (c : Card) (d : Bool) (t z : Nat) : Bool :=
  if c=.probe ∧ t=12 then z.testBit 104 == d else true

def Card.early (c : Card) (b : Bool) (t z : Nat) : Bool :=
  match c with
  | .probe => true
  | .slot l r =>
    if t=8 then z.testBit 106 == b && z.testBit 88 == l && z.testBit 86 == r
    else if t=11 then z.testBit 95 == select b l r
    else true

def Card.check (c : Card) (b d : Bool) (t z : Nat) : Bool :=
  let v := c.out b d
  if t=104 then z%2^13==tag v
  else
    z%4==c.front t &&
      if t=26 then z%2^87==c.header b d
      else if t=91 then z.testBit 15 == !v
      else c.early b t z

def span := 104+13+4
def Card.certify (c : Card) (b d : Bool) :=
  Trace.accepts (c.pick d) (c.check b d) 0 span (c.guess b) 104

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

private theorem row_000 : (Card.slot false false).certify false false=true := by decide +kernel

private theorem row_010 : (Card.slot false false).certify true false=true := by decide +kernel

private theorem row_100 : (Card.slot false true).certify false false=true := by decide +kernel

private theorem row_110 : (Card.slot false true).certify true false=true := by decide +kernel

private theorem row_200 : (Card.slot true false).certify false false=true := by decide +kernel

private theorem row_210 : (Card.slot true false).certify true false=true := by decide +kernel

private theorem row_300 : (Card.slot true true).certify false false=true := by decide +kernel

private theorem row_310 : (Card.slot true true).certify true false=true := by decide +kernel

private theorem row_400 : Card.probe.certify false false=true := by decide +kernel

private theorem row_401 : Card.probe.certify false true=true := by decide +kernel

private theorem row_410 : Card.probe.certify true false=true := by decide +kernel

private theorem row_411 : Card.probe.certify true true=true := by decide +kernel

theorem verified (c : Card) (b d : Bool) : c.certify b d=true := by
  cases c with
  | slot l r =>
    cases l <;> cases r <;> cases b
    · exact row_000
    · exact row_010
    · exact row_100
    · exact row_110
    · exact row_200
    · exact row_210
    · exact row_300
    · exact row_310
  | probe =>
    cases b <;> cases d
    · exact row_400
    · exact row_401
    · exact row_410
    · exact row_411

end Rule30.Quick.Seven.Library.Pulse.Deck
