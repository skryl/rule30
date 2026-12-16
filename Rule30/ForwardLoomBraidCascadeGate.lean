import Rule30.ForwardLoomBraidDuplexProbe

/-! The current raw input is on the low pin in inverted form. The
station carries a code for the previous five bits. One command makes
two active-high emissions with the first strictly earlier than the
second. Both decode as plain Rule 30 cell values. -/
namespace Rule30.ForwardLoom.Braid.Cascade
open Routing (Op)
open Packet (Has evolve agree)
open Plan.Packed (join)
open Scan (rule110)
open Duplex (twice)

def code (f a b c d : Bool) : Nat :=
  let i := 16*f.toNat+8*a.toNat+4*b.toNat+2*c.toNat+d.toNat
  (0x2ec917913009409124c92791180940916ec927913009009164c92791180940912ec917913009009124c92791180940916ec927913009009164c9279118094091 >>> (16*i)) % 65536

def stored (f a b c d e : Bool) := code f a b c d ^^^ e.toNat
def Holds (x : Row) (f a b c d e : Bool) := Has x 0 15 (stored f a b c d e)
def gate (s : Bool) : Op := ⟨13,23,7673154 ^^^ s.toNat,12⟩
def instruction (s : Bool) := (gate s).load
def next (x : Row) := view (run x 13) (-10)

def cone (s : Bool) (w z : Nat) := join 1 23 (gate s).bits (join 1 15 w z)

set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

theorem safe (s : Bool) : (gate s).Safe := by
  have h : ∀v : Bool,∀i : Fin 2,∀j : Fin 8,(gate v).guard i.val j.val=true :=
    by decide +kernel
  exact ⟨by change 12≤13;decide,by change 23≤24;decide,h s⟩

theorem passes : ∀s f a b c d e : Bool,∀z : Fin 16,
    let x := cone s (stored f a b c d e) z.val
    agree 15 (evolve x 13) (stored a b c d e s)=true ∧
    (evolve x 9).testBit 15=rule110 c d e ∧
    (evolve x 13).testBit 15=twice a b c d e := by
  decide +kernel

theorem pinBits : ∀f a b c d e : Bool,
    (stored f a b c d e).testBit 0=(!e) ∧
      ∀v : Bool,∀i : Fin 15,(stored f a b c d v).testBit i.val=
        if i.val=0 then !v else (stored f a b c d e).testBit i.val := by decide +kernel

end Rule30.ForwardLoom.Braid.Cascade
