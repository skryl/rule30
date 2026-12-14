import Rule30.PacketTargetGround

/-!
Select between stored data after one operand has been overwritten.
A fresh blank cell receives the old upper operand. The selector uses
the lower operand or the complemented copy and passes its result to
the next pair. The ordinary scan runs for any number of pairs.
-/
namespace Rule30.Fetch
open Packet Plan.Packed

abbrev Pair := Bool × Bool
abbrev Tape := Nat → Pair

def stock : Nat :=
  0x36594b6594965259496525949652d9652594b65949652d9652594b6594b65949652594b65949652594b65949652d96525949652d96525949652

def raw (d : Pair) := stock ^^^ (d.1.toNat <<< 191) ^^^ (d.2.toNat <<< 259)
def header (s : Bool) := 0x1949652 ^^^ (s.toNat <<< 25)

def body : Nat :=
  0x320d3720d3704dc13704dc13704dc834dc13720d3704dc834dc13720d3720d3704dc13720d3704dc13720d3704dc834dc13704dc834dc13704d

def code (d : Pair) :=
  body ^^^ (d.1.toNat <<< 184) ^^^ (d.1.toNat <<< 187) ^^^
    (d.2.toNat <<< 252) ^^^ (d.2.toNat <<< 255)

def state (s : Bool) := if s then 9 else 8

def pick (d : Pair) (s : Bool) := if s then d.1 else !d.2

/-- Physical command written to the original upper site. -/
def command (s b : Bool) := b ^^ s

/-- The later selector, allowing replacement of the command by q. -/
def select (s b q : Bool) := if b then s else q

/-- New value in a third cell, previously zero. -/
def copy (s b q : Bool) := b && !(s && q)

/-- If the selector or the command has been changed, an older
value can still distinguish two histories with identical fresh data. -/
def route (s b q e x y : Bool) :=
  if e then (x && (s || !b || (q && y))) else ((!y) || (!s && b && !q))

theorem normal (s a b : Bool) :
    select s b (command s b)=s ∧ copy s b (command s b)=b ∧
    route s b (command s b) s a b=pick (a,b) s := by decide +revert

theorem choose (s b x y : Bool) :
    route s b (command s b) s x y=pick (x,y) s := by decide +revert

theorem if_blank (s q x y : Bool) :
    select s false q=q ∧ route s false q q x y=pick (x,y) q := by decide +revert

private def cuts (n a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let m := n - loss ((a >>> (n-6)) &&& 63)
    (458+m) :: cuts m (evolve (a &&& ones n) 3) k

def reader : Machine Pair Bool where
  width := 458
  ticks := 312
  size := 4
  command := code
  state := state
  act := pick
  lengths := fun d s => cuts 462 (join 1 458 (code d) (state s)) 104

local instance (p : Pair → Prop) [∀ d, Decidable (p d)] :
    Decidable (∀ d, p d) :=
  decidable_of_iff (∀ a b : Bool, p (a,b))
    ⟨fun h d => h d.1 d.2, fun h a b => h (a,b)⟩

set_option maxRecDepth 25000
set_option maxHeartbeats 12000000

theorem valid : reader.Valid := by constructor <;> decide +kernel

abbrev Ready := reader.Ready

end Rule30.Fetch
