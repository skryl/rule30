/-! Positive rays in increasing order from the low bit. The carrier
supplies the two western neighbors, with values 0,0,1,1 for its
low packed input over four ticks. No eastern bit influences an
earlier ray. Truncate only at the end of each four-tick block. -/
namespace Rule30.WriteChain.Bank.ForkCheck

def pulse (x b : Nat) :=
  let z := Nat.lor (Nat.shiftLeft x 2) b
  Nat.xor z (Nat.lor (Nat.shiftRight z 1) x)

def four (x : Nat) := pulse (pulse (pulse (pulse x 0) 0) 1) 1
def mask (w : Nat) := (1 <<< w)-1
def turn (x : Nat) := Nat.land (four x) (mask 214124)

def blocks (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => turn (blocks x n)

def start (r : Bool) : Nat :=
  0x42fd60f56377f6daf2ecc4c022a0a2 + 2^117*r.toNat + 2^121

def prefixOf (x : Nat) := x &&& mask 214123
def lastBit (x : Nat) := x.testBit 214123

def check (x y : Nat) : Bool :=
  (prefixOf x == prefixOf y) &&
  (prefixOf (blocks x 4) == prefixOf x) &&
  lastBit x && !lastBit y && !lastBit (blocks x 4) && lastBit (blocks x 8)

def computed := check (blocks (start false) 77500) (blocks (start true) 77500)

theorem join (z v w i n j : Nat) (h : blocks z i=v) (e : blocks v n=w) (l : i+n=j) :
    blocks z j=w := by
  have a (u : Nat) : blocks z (i+u)=blocks v u := by
    induction u with
    | zero => exact h
    | succ u ih => rw [←Nat.add_assoc,blocks,blocks,ih]
  rw [←l,a,e]

theorem finish (x y : Nat) (a : blocks (start false) 77500=x)
    (b : blocks (start true) 77500=y) (e : check x y=true) : computed=true := by
  rw [computed,a,b,e]

end Rule30.WriteChain.Bank.ForkCheck
