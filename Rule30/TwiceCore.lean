import Rule30.DiamondSubtract

/-!
Two subtractions on the same storage rays. A one-bit low digit
selects when the single incoming borrow reaches the higher digits.
The two results can be read at dates independent of all input bits.
-/
namespace Rule30.Twice
open Packet Plan.Packed
open Diamond (Digits borrow difference number)

def stock : Nat :=
  0xd9652d965259496525949652d9652d9652594b65949652594b65949652d96525949652594b659496525949652d96525949652

def raw (b : Bool) := stock ^^^ (b.toNat <<< 123)

def header (u : Bool) := 0x2000404452949652 ^^^ (u.toNat <<< 24)

def delay (u : Bool) := if u then 27 else 15

def body : Nat :=
  0xc834dc834dc13704dc13704dc834dc834dc13720d3704dc13720d3704dc834dc13704dc13720d3704dc13704dc834dc13704d

def code (b : Bool) := body ^^^ (b.toNat <<< 116) ^^^ (b.toNat <<< 119)

def state (c : Bool) := if c then 8 else 9

def carry (b c : Bool) := c && !b

private def cuts (n a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let m := n - loss ((a >>> (n-6)) &&& 63)
    (404+m) :: cuts m (evolve (a &&& ones n) 3) k

def reader : Machine Bool Bool where
  width := 404
  ticks := 264
  size := 4
  command := code
  state := state
  act := carry
  lengths := fun b c => cuts 408 (join 1 404 (code b) (state c)) 88

set_option maxRecDepth 25000
set_option maxHeartbeats 12000000

theorem valid : reader.Valid := by constructor <;> decide +kernel

abbrev Ready := reader.Ready

theorem carry_step (d : Digits) (i : Nat) :
    borrow d true (i+1)=carry (d i) (borrow d true i) := by
  rw [Diamond.next_borrow,DifferenceAux]
where
  DifferenceAux : (borrow d true i && difference d true i) =
      carry (d i) (borrow d true i) := by
    unfold difference
    cases d i <;> cases borrow d true i <;> rfl

theorem carried (d : Digits) (k : Nat) :
    reader.advance true d k=borrow d true k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Machine.advance,ih,carry_step]; rfl

end Rule30.Twice
