import Rule30.DrumEastLampDoubleTable

/-! Validate all 65,536 joint update tables. The two positions that
read an external input are common to every table. In an ordinary
slot, XOR uses a constant high front pin so it emits no marker. -/
namespace Rule30.DrumEast.Lamp.Branch.Double
open Short (Index bits full fill mux muxBit fullBit fillBit bit)
open Rotor.Front.Pair.Compass.Cases (band)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

def reads (k : Nat) := k==2 || k==5

def select (l : Layer) (i : Index) :=
  bits (l.g0.testBit i.val) (l.g1.testBit i.val) (l.g2.testBit i.val)
    (l.g3.testBit i.val) false

def conditional (k : Nat) := if k%12<4 then 16+k%12 else 28+k%12

def decode (r : Bool) (k : Nat) (d : Bool) : Nat × Bool :=
  if r then (conditional k,d) else if k=6 then (16,true) else (k,false)

def out (r : Bool) (l : Layer) (d : Bool) (a b : Nat) :=
  let x := l.g0 ^^^ fill d
  let front := a ^^^ (b &&& x)
  let restrict := a &&& (b ||| (full ^^^ x))
  let parity := a ^^^ b ^^^ x
  let discard := mux x (full ^^^ b) a
  let nor := full ^^^ (a ||| b)
  let nand := full ^^^ (a &&& b)
  let negative := mux x nor a
  let switch := mux x nand nor
  let p01 := mux l.g1 restrict front
  let p23 := mux l.g1 discard parity
  let p45 := mux l.g1 switch negative
  if r then mux l.g3 (mux l.g2 p01 p45) (mux l.g2 p23 p01)
  else mux a (mux b l.g3 l.g2) (mux b l.g1 l.g0)

def simulate (d a b : Bool) : Nat → Nat × Nat
  | 0 => (fill a,fill b)
  | k+1 =>
    let q := simulate d a b k
    (q.2,out (reads k) (layer k) d q.1 q.2)

theorem certified : ∀d a b,
    let q := simulate d a b 8
    q.2=band 16 (bit a b d) ∧ (q.1 ^^^ q.2)=band 16 (8+bit a b d) := by
  decide +kernel

private theorem scalar : ∀read p q r s d a b : Bool,
    let x := xor p d
    let front := xor a (b && x)
    let restrict := a && (b || xor true x)
    let parity := xor (xor a b) x
    let discard := if x then xor true b else a
    let nor := xor true (a || b)
    let nand := xor true (a && b)
    let negative := if x then nor else a
    let switch := if x then nand else nor
    let p01 := if q then restrict else front
    let p23 := if q then discard else parity
    let p45 := if q then switch else negative
    let pair := if s then (if r then p01 else p45) else (if r then p23 else p01)
    let g := if a then (if b then s else r) else (if b then q else p)
    let u := decode read (bits p q r s false) d
    (if read then pair else g)=write u.1 u.2 a b := by decide +kernel

theorem outBit (i : Index) (r : Bool) (l : Layer) (d : Bool) (a b : Nat) :
    let u := decode r (select l i) d
    (out r l d a b).testBit i.val=write u.1 u.2 (a.testBit i.val) (b.testBit i.val) := by
  have t := scalar r (l.g0.testBit i.val) (l.g1.testBit i.val) (l.g2.testBit i.val)
    (l.g3.testBit i.val) d (a.testBit i.val) (b.testBit i.val)
  cases r <;>
    simp only [out,muxBit,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,fullBit,
      fillBit,select,Bool.false_eq_true,if_false,if_true] at t ⊢ <;> exact t

theorem coded (r d : Bool) (l : Layer) (i : Index) :
    let u := decode r (select l i) d
    u.1≠6 ∧ (r=true → 16≤u.1 ∧ u.2=d) :=
  (show ∀r d p q s t : Bool,
    let u := decode r (bits p q s t false) d
    u.1≠6 ∧ (r=true → 16≤u.1 ∧ u.2=d) by decide +kernel) r d _ _ _ _

end Rule30.DrumEast.Lamp.Branch.Double
