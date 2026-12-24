import Rule30.CouplerStripeBankForkBits

/-! The packed row starts at site -134. A six-tick block consumes a complete cycle of the two left neighbours. Every index of interest lies at or below ray 22508. -/
namespace Rule30.CounterBranch.Relay
open WriteChain.Bank.ForkCheck (pulse mask)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def word (q r s : Bool) : Nat :=
  0x36124bd4279787bd64d720501267d709de3b + 2^133*q.toNat + 2^134*r.toNat + 2^139*s.toNat

def lower (a : Bool) : Nat := if a then 17 else 110
def upper (a s : Bool) : Nat := if a then (if s then 7677 else 7727) else 22501
def mux (q r s : Bool) : Bool := if s then r else q

def drive (i : Nat) : Nat := if i%6=1 ∨ i%6=3 then 1 else 0

def six (w : Nat) :=
  pulse (pulse (pulse (pulse (pulse (pulse w 0) 1) 0) 1) 0) 0

def turn (w : Nat) := Nat.land (six w) (mask 22643)

def blocks (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => turn (blocks w n)

def bit (w j : Nat) := w.testBit (j+134)
def before (w j : Nat) := w &&& mask (j+134)

def small (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => pulse (small w n) (drive n)

def seen (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => small w n ||| seen w n

def path (w p i j : Nat) : Bool :=
  let m := mask (j+133)
  ((seen w p ||| mask (i+134)) &&& m) == m

def split (w p j : Nat) : Bool :=
  (before (small w p) j == before w j) &&
  (bit (small w (p+p)) j ^^ bit (small w p) j)

def check (q r s : Bool) (w : Nat) : Bool :=
  let a := q && r
  let j := lower a
  let k := upper a s
  split w 6 j && split w 12 k &&
  path w 6 1 j && (!a || path w 12 1577 k) &&
  (bit w 1 == a) && (bit w 1580 == (a && s)) &&
  (bit w k == mux q r s) && (!a || (bit (small w 6) 1577 == s))

def common (a : Bool) : Nat := if a then 1577 else 22501

def old (q r s : Bool) := if s then (q && r) else (q || r)

def contact (q r s : Bool) (w : Nat) : Bool :=
  (before (small w 24) 22509 == before w 22509) &&
  (bit (small w 3) 22501 == mux q r s) &&
  bit w 22505 && (bit w 22506 == mux q r s) && (bit w 22507 == old q r s) &&
  path w 24 22501 22509

def test (q r : Bool) (x y : Nat) :=
  check q r false x && check q r true y && contact q r false x && contact q r true y &&
  (before x (common (q && r)) == before y (common (q && r)))

def checked (q r : Bool) :=
  test q r (blocks (word q r false) 7704) (blocks (word q r true) 7704)

theorem join (z v w i n j : Nat) (h : blocks z i=v) (e : blocks v n=w) (l : i+n=j) :
    blocks z j=w := by
  have a (u : Nat) : blocks z (i+u)=blocks v u := by
    induction u with
    | zero => exact h
    | succ u ih => rw [←Nat.add_assoc,blocks,blocks,ih]
  rw [←l,a,e]

theorem finish (q r : Bool) (x y : Nat)
    (a : blocks (word q r false) 7704=x) (b : blocks (word q r true) 7704=y)
    (e : test q r x y=true) : checked q r=true := by
  rw [checked,a,b,e]

end Rule30.CounterBranch.Relay
