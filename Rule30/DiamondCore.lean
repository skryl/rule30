import Rule30.PacketTargetGround

/-!
A single physical bit holds the incoming controller. Each instruction
has just two variable sites. Both are rewritten, and a nonlinear
update of the first rewritten bit can reach the next controller.
-/
namespace Rule30.Diamond
open Packet Plan.Packed

abbrev Data := Bool × Bool
abbrev Program := Nat → Data

def stock : Nat :=
  0x594b6594b6594b65949652594b6594b65949652d96525949652d9652d9652d96525949652594b65949652594b6594b659496525949652

/-- In each instruction the sole variable cells are at 347 and 435. -/
def packet (d : Data) :=
  stock ^^^ (d.1.toNat <<< 347) ^^^ (d.2.toNat <<< 435)

def state (c : Bool) :=
  0x994b659496525949652 ^^^ (c.toNat <<< 73)

/-- At tick 48, the bit at the upper address is this value. -/
def updated (c b : Bool) := (!b) ^^ c

/-- At tick 109, the lower address has been rewritten. -/
def rewrite (c u v : Bool) := u ^^ (c && !v)

/-- At tick 110 the rewritten bit has been complemented. -/
def route (c u z : Bool) := if c then ((!u) && z) else u

def act (d : Data) (c : Bool) := if c then (!d.1 && d.2) else d.1

theorem table (c a b : Bool) :
    route c a (!(rewrite c a (updated c b)))=act (a,b) c := by decide +revert

theorem address (c u z : Bool) :
    route c u z ^^ route c u (!z) = (c && !u) := by decide +revert

theorem ports (c : Bool) (d : Data) :
    (state c).testBit 73=c ∧ (packet d).testBit 347=d.1 ∧
    (packet d).testBit 435=d.2 := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> cases c <;> decide

theorem literal (c : Bool) (d : Data) (i : Nat) :
    (state c).testBit i=(if i=73 then c else (state false).testBit i) ∧
    (packet d).testBit i=(if i=347 then d.1 else if i=435 then d.2 else stock.testBit i) := by
  by_cases h : i=73
  · subst i
    exact ⟨(ports c d).1,by rcases d with ⟨a,b⟩;cases a <;> cases b <;> decide⟩
  by_cases l : i=347
  · subst i
    exact ⟨by cases c <;> decide,(ports c _).2.1⟩
  by_cases k : i=435
  · subst i
    exact ⟨by cases c <;> decide,(ports c _).2.2⟩
  have f (n : Nat) (q : i≠n) (x : Bool) : (x.toNat <<< n).testBit i=false := by
    cases x
    · simp
    · simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,q,Ne.symm q]
  simp [packet,state,h,l,k,Nat.testBit_xor,f _ h,f _ l,f _ k]

private def cuts (n a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let m := n - loss ((a >>> (n-6)) &&& 63)
    (436+m) :: cuts m (evolve (a &&& ones n) 3) k

def reader : Machine Data Bool where
  width := 436
  ticks := 288
  size := 76
  command := packet
  state := state
  act := act
  lengths := fun d c => cuts 512 (join 1 436 (packet d) (state c)) 96

local instance (p : Data → Prop) [∀ d, Decidable (p d)] :
    Decidable (∀ d, p d) :=
  decidable_of_iff (∀ a b : Bool, p (a,b))
    ⟨fun h d => h d.1 d.2, fun h a b => h (a,b)⟩

set_option maxRecDepth 25000
set_option maxHeartbeats 12000000

theorem valid : reader.Valid := by constructor <;> decide +kernel

abbrev Ready := reader.Ready

end Rule30.Diamond
