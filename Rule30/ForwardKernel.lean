import Rule30.Stride
import Rule30.Locality

/-!
An iterated one-cell gate. At every boundary the current value is one
literal site followed by 001. A small feedback path copies it, inverts it
one site to the right and returns to the original copy site. Each of these
sites can independently replace the operand of the next instruction.
-/
namespace Rule30.Forward
open Packet Plan.Packed Stride

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

abbrev Op := Fin 4
abbrev Gate := Fin 16

/-- Truth-table bits in order 00, 01, 10, 11. -/
def value (f : Gate) (x y : Bool) :=
  f.val.testBit (2*x.toNat + y.toNat)

def opcode (f : Gate) (y : Bool) : Op :=
  ⟨(value f false y).toNat + 2*(value f true y).toNat,
    by cases value f false y <;> cases value f true y <;> decide⟩

def act (u : Op) (x : Bool) := u.val.testBit x.toNat

theorem table (f : Gate) (x y : Bool) : act (opcode f y) x = value f x y := by
  decide +revert +kernel

theorem nand (x y : Bool) : value 7 x y = !(x && y) := by decide +revert

def state (s : Bool) : Nat := if s then 9 else 8

/-- The letters stand for the two compatible binary words
10110010000011 and 10110010110000010011, in increasing site order. -/
private def tiles (s : String) : Nat :=
  s.toList.foldr (fun c tail =>
    if c = 'A' then join 1 14 12365 tail else join 1 20 820045 tail) 0

def packet : Op → Nat
  | 0 => tiles "AABAABABABABABABBABBABAAABB"
  | 1 => tiles "AABAAABAABBABBABBABBABAAABB"
  | 2 => tiles "AABAABABABABABABBBABABAAABB"
  | _ => tiles "AABAAABAABBABBABBBABABAAABB"

/-- Every physical cell in a fixed gate's command packet is constant,
a literal of its external argument, or the complement of that literal. -/
theorem literals (f : Gate) (k : Nat) :
    (∃ b, ∀ y, (packet (opcode f y)).testBit k = b) ∨
    (∀ y, (packet (opcode f y)).testBit k = y) ∨
    (∀ y, (packet (opcode f y)).testBit k = !y) := by
  cases hf : (packet (opcode f false)).testBit k <;>
    cases ht : (packet (opcode f true)).testBit k
  · exact .inl ⟨false,fun y => by cases y <;> assumption⟩
  · exact .inr (.inl (fun y => by cases y <;> assumption))
  · exact .inr (.inr (fun y => by cases y <;> assumption))
  · exact .inl ⟨true,fun y => by cases y <;> assumption⟩

private def cuts (n a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let m := n - loss ((a >>> (n-6)) &&& 63)
    (456+m) :: cuts m (evolve (a &&& ones n) 3) k

def reader : Machine Op Bool where
  width := 456
  ticks := 312
  size := 4
  command := packet
  state := state
  act := act
  lengths := fun c x => cuts 460 (join 1 456 (packet c) (state x)) 104

theorem valid : reader.Valid := by
  constructor <;> decide +kernel

/-- Overwrite exactly one site in a diagnostic copy of the row. -/
def put (r : Row) (i : Int) (x : Bool) : Row :=
  fun k => if k = i then x else r k

namespace Cert

def edit (a i : Nat) (x : Bool) :=
  if a.testBit i = x then a else a ^^^ (2^i)

theorem edited {r : Row} {j : Int} {n a : Nat} (h : Has r j n a)
    (i : Nat) (x : Bool) : Has (put r (j+i) x) j n (edit a i x) := by
  intro k hk
  simp only [edit, put, Int.add_right_inj, Int.ofNat_inj, ← h k hk]
  by_cases eq : k = i
  · subst k
    cases hb : a.testBit i <;> cases x <;>
      simp [hb, Nat.testBit_xor, Nat.testBit_two_pow]
  · simp [eq, Ne.symm eq, Nat.testBit_xor, Nat.testBit_two_pow]
    split <;> simp [eq, Ne.symm eq, Nat.testBit_xor, Nat.testBit_two_pow]

def strip (d c : Op) (x : Bool) :=
  join 1 456 (packet d) (join 1 456 (packet c) (state x))

def answer (d c : Op) (z : Bool) :=
  join 1 456 (packet d) (state (act c z))

def plan14 (x : Bool) := parse (if x then "313133" else "131333")
def plan15 := List.replicate 99 true
def plan16 := [false,true,false] ++ List.replicate 97 true

theorem times (x : Bool) :
    elapsed (plan14 x) = 14 ∧ elapsed plan15 = 297 ∧ elapsed plan16 = 296 := by
  decide +revert +kernel

/-- Words in coordinates moving right one site per tick. Site 912
at tick zero is the operand. Sites 890, 890 and 888 at ticks 14, 15
and 16 have laboratory offsets −8, −7 and −8 from the operand. -/
def a14 (d c : Op) (x : Bool) := evolve (strip d c x) 14
def a15 (d c : Op) (x z : Bool) := edit (evolve (strip d c x) 15) 890 (!z)
def a16 (d c : Op) (x z : Bool) := edit (evolve (strip d c x) 16) 888 z

theorem to14 (d c : Op) (x : Bool) :
    checkSteps (a14 d c x) 897 916 (strip d c x) (plan14 x) = true ∧
    (a14 d c x).testBit 890 = x := by decide +revert +kernel

theorem to15 (d c : Op) (x z : Bool) :
    agree 895 (evolve (edit (a14 d c x) 890 z) 1) (a15 d c x z) = true ∧
    agree 895 (edit (a15 d c x x) 890 (!z)) (a15 d c x z) = true ∧
    (a15 d c x z).testBit 890 = !z := by decide +revert +kernel

theorem to16 (d c : Op) (x z : Bool) :
    (evolve (a15 d c x z) 1).testBit 888 = z ∧
    agree 893 (edit (evolve (a15 d c x x) 1) 888 z) (a16 d c x z) = true := by
  decide +revert +kernel

theorem from15 (d c : Op) (x z : Bool) :
    checkSteps (answer d c z) 460 895 (a15 d c x z) plan15 = true := by
  decide +revert +kernel

theorem from16 (d c : Op) (x z : Bool) :
    checkSteps (answer d c z) 460 893 (a16 d c x z) plan16 = true := by
  decide +revert +kernel

end Cert
end Rule30.Forward
