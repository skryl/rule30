import Rule30.LampMissResult

/-!
When the three cells between sites one and five are zero, those
sites write their XOR to the middle cell two ticks later. The east
side decides whether a one there produces a low alarm. This table
uses sites six through nine, independently of either input.
-/
namespace Rule30.Quick.LampRail
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

def phase (t : Nat) := t=1 ∨ t=3 ∨ t=5
def masks (t : Nat) (b : Bool) :=
  if t=1 then (if b then 0x4647 else 0)
  else if t=3 then (if b then 0xa8a8 else 0x222a)
  else if b then 0x5757 else 0x4444

def key (a b c d : Bool) := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

def permit (v t : Nat) (b : Bool) :=
  (masks t b).testBit (key (v.testBit 5) (v.testBit 6) (v.testBit 7) (v.testBit 8))

def put (x k : Nat) (b : Bool) := (x ||| (2^k)) ^^^ (if b then 0 else 2^k)
def send (v : Nat) (a b : Bool) := put (put v 0 a) 4 b
def got (v : Nat) (a b c : Bool) := put (sweep (send v a b) 2) 2 c
def pre (v t : Nat) (a b c : Bool) := sweep (got v a b c) (5-t)
def post (v t : Nat) (a b c : Bool) := Watched.tick false (pre v t a b c)

def blank (v : Nat) := !v.testBit 1 && !v.testBit 2 && !v.testBit 3

def test (v t : Nat) (a b c : Bool) :=
  !(pre v t a b c).testBit 0 && LampLag.high (post v t a b c) &&
    (mark (post v t a b c) == (permit v t b && c))

theorem table : ∀ i : Fin 4, ∀ j : Fin 128, ∀ l : Fin 3, ∀ a b c,
    test (i.val%2 + 16*(i.val/2)+32*j.val) (1+2*l.val) a b c=true := by decide +kernel

end Rule30.Quick.LampRail
