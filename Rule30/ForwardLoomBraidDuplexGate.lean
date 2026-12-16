import Rule30.ForwardLoomBraidScanPatch

/-! A fixed two-layer transducer. A 15-cell word encodes four previous
inputs and a raw current input. At two times in each round a single
site shows the active-low Rule 110 updates of depths one and two. -/
namespace Rule30.ForwardLoom.Braid.Duplex
open Routing (Op)
open Packet (Has evolve agree)
open Plan.Packed (join)
open Scan (rule110)

def twice (a b c d e : Bool) := rule110 (rule110 a b c) (rule110 b c d) (rule110 c d e)

def code (a b c d : Bool) : Nat :=
  let i := 8*a.toNat+4*b.toNat+2*c.toNat+d.toNat
  (0x3430429819306b5828302298173051d83430629819306b5878306298173051d8 >>> (16*i)) % 65536

def stored (a b c d e : Bool) := code a b c d ^^^ e.toNat
def Holds (x : Row) (a b c d e : Bool) := Has x 0 15 (stored a b c d e)
def gate (s : Bool) : Op := ⟨12,21,891422 ^^^ s.toNat,11⟩
def instruction (s : Bool) := (gate s).load
def next (x : Row) := view (run x 12) (-9)

def cone (s a b c d e : Bool) (z : Nat) :=
  join 1 21 (gate s).bits (join 1 15 (stored a b c d e) z)

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem safe (s : Bool) : (gate s).Safe := by
  have h : ∀v : Bool,∀i : Fin 2,∀j : Fin 8,(gate v).guard i.val j.val=true :=
    by decide +kernel
  exact ⟨by change 11≤12;decide,by change 21≤22;decide,h s⟩

theorem passes : ∀s a b c d e : Bool,∀z : Fin 8,
    agree 15 (evolve (cone s a b c d e z.val) 12) (stored b c d e s)=true ∧
    (evolve (cone s a b c d e z.val) 2).testBit 27=(!rule110 b c d) ∧
    (evolve (cone s a b c d e z.val) 9).testBit 20=(!twice a b c d e) := by
  decide +kernel

theorem pinBits : ∀a b c d e : Bool,
    (stored a b c d e).testBit 0=e ∧
      ∀v : Bool,∀i : Fin 15,(stored a b c d v).testBit i.val=
        if i.val=0 then v else (stored a b c d e).testBit i.val := by decide +kernel

end Rule30.ForwardLoom.Braid.Duplex
