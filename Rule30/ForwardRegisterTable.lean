import Rule30.ForwardRegisterBoard
import Rule30.TransitSampleTable

/-!
At a time offset, tabulate the measured bits over every phase and
every raw payload. The strict prefix repeats over phases. Everything
above the payload can be discarded by one-way causality. Equality
of these finite tables therefore suffices for an exact return for
all times and all upper continuations.
-/
namespace Rule30.ForwardRegister.Board
open RingScan StripBits
open Controlled.Exact.Codes (join numeric)
open ForwardWall (Through)
open Transit.Experiments (pack pack_lt pack_eq)

def instanceAt (b : Board) (k v : Nat) := b.plant (b.origin k) v.testBit
def entry (b : Board) (t k v : Nat) :=
  let y := steps (b.instanceAt k v) t
  number (join b.n (b.low y) (b.high y)) (b.n+b.W)
def line (b : Board) (t k : Nat) := pack (2^(b.n+b.W)) (b.entry t k) (2^b.W)
def table (b : Board) (t : Nat) :=
  pack ((2^(b.n+b.W))^(2^b.W)) (b.line t) (2^b.n)
def bits (b : Board) := (b.n+b.W)*2^b.W*2^b.n

variable {b : Board} {y : Tape} {a d k v : Nat}

theorem entry_lt (b : Board) (t k v : Nat) : b.entry t k v<2^(b.n+b.W) := small _ _

theorem line_lt (b : Board) (t k : Nat) : b.line t k<(2^(b.n+b.W))^(2^b.W) :=
  pack_lt (b.entry_lt t k) _

theorem bound (b : Board) (t : Nat) : b.table t<2^b.bits := by
  rw [bits,Nat.pow_mul,Nat.pow_mul]
  exact pack_lt (b.line_lt t) _

theorem listed (e : b.table a=b.table d) (u : k<2^b.n) (w : v<2^b.W) :
    b.Stored (steps (b.instanceAt k v) a) (steps (b.instanceAt k v) d) := by
  have z := pack_eq (b.line_lt a) (b.line_lt d) e k u
  have r := pack_eq (b.entry_lt a k) (b.entry_lt d k) z v w
  unfold entry at r
  have g := Controlled.Exact.Codes.split.mp (numeric.mp r)
  rw [Controlled.Exact.Codes.tail,Controlled.Exact.Codes.tail] at g
  refine ⟨?_,g.2⟩
  intro j hj
  simpa only [join,if_pos hj] using g.1 j hj

theorem Valid.represented (h : b.Valid) (e : b.Stem y k) :
    Through y (b.instanceAt (k%2^b.n) (number (b.high y) b.W)) (b.u+b.W-1) := by
  intro j hj
  rw [instanceAt,plant]
  by_cases r : j<b.u
  · rw [if_pos r,e j (by omega),h.prefix k j (by omega)]
  have l : 2≤b.W := by unfold W;omega
  rw [if_neg r,label _ _ _ (by omega),high,show b.u+(j-b.u)=j by omega]

theorem Valid.returned (h : b.Valid) (z : b.table a=b.table d) (e : b.Stem y k) :
    b.Stored (steps y a) (steps y d) := by
  have c := h.represented e
  have f := listed z (Nat.mod_lt k (Nat.two_pow_pos b.n)) (small (b.high y) b.W)
  exact (h.cells (c.time a)).trans (f.trans (h.cells (c.time d)).symm)

end Rule30.ForwardRegister.Board
