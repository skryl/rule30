import Rule30.FourArithmetic

/-!
A 500-cell packet for the higher digits. The state toggles the
current digit and continues exactly while the old digits are zero.
The first two digits will select one of four arrival dates.
-/
namespace Rule30.Four
open Packet Plan.Packed
open Diamond (Digits borrow)
open Twice (state carry carry_step)

def stock : Nat :=
  0xd9652d96525949652594965259496525949652d9652d9652d96525949652594b65949652d9652d9652594b65949652594b659496525949652d96525949652

def raw (b : Bool) := stock ^^^ (b.toNat <<< 123)

def body : Nat :=
  0xc834dc834dc13704dc13704dc13704dc13704dc834dc834dc834dc13704dc13720d3704dc834dc834dc13720d3704dc13720d3704dc13704dc834dc13704d

def code (b : Bool) := body ^^^ (b.toNat <<< 116) ^^^ (b.toNat <<< 119)

def timerStock : Nat :=
  0xd9652d9652594965259496525949652594b65949652d9652d9652594b6594b6594b65949652d9652594965259496525949652d96525949652

def timerRaw (v : Bool) := timerStock ^^^ (v.toNat <<< 327)

def timerBody : Nat :=
  0xc834dc834dc13704dc13704dc13704dc13720d3704dc834dc834dc13720d3720d3720d3704dc834dc13704dc13704dc13704dc834dc13704d

def timerCode (v : Bool) := timerBody ^^^ (v.toNat <<< 320) ^^^ (v.toNat <<< 323)

def lag (v : Bool) := if v then 324 else 300
def low (u v : Bool) := u.toNat+2*v.toNat
def beginAt (u v : Bool) := Twice.delay u+lag v

theorem delay (u v : Bool) : beginAt u v=315+12*low u v := by decide +revert

private def cuts (n a : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let m := n - loss ((a >>> (n-6)) &&& 63)
    (500+m) :: cuts m (evolve (a &&& ones n) 3) k

def reader : Machine Bool Bool where
  width := 500
  ticks := 324
  size := 4
  command := code
  state := state
  act := carry
  lengths := fun b c => cuts 504 (join 1 500 (code b) (state c)) 108

set_option maxRecDepth 25000
set_option maxHeartbeats 12000000

theorem valid : reader.Valid := by constructor <;> decide +kernel

abbrev Ready := reader.Ready

theorem carried (d : Digits) (k : Nat) :
    reader.advance true d k=borrow d true k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Machine.advance,ih,carry_step];rfl

end Rule30.Four
