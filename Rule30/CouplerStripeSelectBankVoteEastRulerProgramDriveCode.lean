import Rule30.Basic

/-! A seventeen-cell eastern suffix with a one-bit instruction.
The low four cells encode independent operands and accumulator.
On a zero operand pair the mode and accumulator each occupy a
single site. The word itself returns in a new state after 32 ticks. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Select which value of the low address bit enables the write. -/
def write (op a b c : Bool) : Bool := c ^^ ((a == op) && !b)

def code (op a b c : Bool) : Nat :=
  0x14f00 + 64*(!op).toNat + 8*a.toNat + 4*b.toNat +
    2*(if op then a && b else a || b).toNat +
    (c ^^ (if op then !a && b else a)).toNat

theorem pins (op a b c : Bool) :
    let u := code op a b c
    u < 2^17 ∧ u.testBit 16=true ∧ u.testBit 15=false ∧
    u.testBit 6=(!op) ∧ u.testBit 3=a ∧ u.testBit 2=b := by
  decide +revert +kernel

theorem idle (op c : Bool) :
    code op false false c=0x14f00+64*(!op).toNat+c.toNat := by
  decide +revert +kernel

/-- The right-moving frame is stored low bit first. -/
def hop (u : Nat) := u ^^^ ((u >>> 1) ||| (u >>> 2))

def walk (u : Nat) : Nat → Nat
  | 0 => u
  | k+1 => hop (walk u k)

theorem cycle (op a b c : Bool) :
    walk (code op a b c) 32=code op (!a) (b ^^ a) (write op a b c) := by
  decide +revert +kernel

/-- Search for the first low guard, retaining exactly the
fuel used in the physical chain. -/
def count (u k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if u.testBit k then count (hop u) k n+1 else 0

/-- Packed word and elapsed time after i successive transfers.
With first source p, transfer i uses guard p+1-i until i=p+1. -/
def stages (p u : Nat) : Nat → Nat × Nat
  | 0 => (u,0)
  | i+1 =>
    let q := stages p u i
    let d := count q.1 (p+1-i) (i+1)+1
    (walk q.1 d,q.2+d)

def traverse := stages 14

def tap (u i : Nat) := (traverse u i).1.testBit (14-i)

theorem channels (op a b c : Bool) :
    let u := code op a b c
    tap u 11=a ∧ tap u 12=b ∧ tap u 14=c ∧
    (traverse u 15).1.testBit 0=(!write op a b c) ∧
    (traverse u 16).2<32 := by
  decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive
