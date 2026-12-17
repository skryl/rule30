import Rule30.LampMissResult

/-!
Check a trip from an accepted command into newly reached storage and
back to the same stationary receiver. The plan gives locations for
inspection only. It does not supply instructions to the clock.
-/
namespace Rule30.Quick.LampHop
open LampFifth (before after)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Force evaluation at block boundaries for the finite kernel checks. -/
def chunks (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 =>
    let y := chunks x n
    if y=0 then word 0 64 else word y 64

def go (x n : Nat) :=
  let y := chunks x (n/64)
  if y=0 then word 0 (n%64) else word y (n%64)

theorem chunks_eq (x n : Nat) : chunks x n=word x (64*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chunks,Nat.mul_succ,word_add,ih]
    split
    · next h => rw [h]
    rfl

theorem go_eq (x n : Nat) : go x n=word x n := by
  have g := word_add x (64*(n/64)) (n%64)
  rw [show 64*(n/64)+n%64=n by omega] at g
  rw [go,chunks_eq x,g]
  split
  · next h => rw [h]
  rfl

/-- Tick-zero sites are numbered from one. A packed index k
denotes the ordinary site k+1. -/
def bit (x t k : Nat) := (sweep x t).testBit k

def safe (x t k : Nat) (b : Bool) := bit x t k=b ∨ (before x k t).testBit 0=false

def stored (x t k : Nat) (b : Bool) :=
  if bit x t k=b then Quick.next x else after x k t

def accepts (x t : Nat) :=
  ∀ b, safe x t 4 b ∧ Pace.Active (stored x t 4 b) ∧ mark (stored x t 4 b)=b

structure Trip where
  start : Nat
  distance : Nat
  finish : Nat
  first : Bool
  last : Bool
  deriving Repr

namespace Trip
variable (s : Trip)

def relay := s.start+s.distance
def index := 4+s.distance
def site : Int := 1+↑s.index

def Order :=
  (s.start%8=1 ∨ s.start%8=3 ∨ s.start%8=4 ∨ s.start%8=5) ∧
  (s.finish%8=1 ∨ s.finish%8=3 ∨ s.finish%8=4 ∨ s.finish%8=5) ∧
  s.start/8<s.relay/8 ∧ s.relay/8<s.finish/8

def startWord (x : Nat) := go x (s.start/8)
def finishWord (x : Nat) := go x (s.finish/8)

def outward (x : Nat) (a : Bool) :=
  go (stored (s.startWord x) (s.start%8) 4 a) (s.relay/8-s.start/8-1)

def returnWord (x : Nat) (a b : Bool) :=
  stored (s.outward x a) (s.relay%8) s.index b

def arrive (x : Nat) (a b : Bool) :=
  go (s.returnWord x a b) (s.finish/8-s.relay/8-1)

def Real (x : Nat) :=
  s.Order ∧ accepts (s.startWord x) (s.start%8) ∧
  bit (s.startWord x) (s.start%8-1) 4=(!s.first) ∧
  bit (s.startWord x) (s.start%8) 4=s.first ∧
  bit (go x ((s.relay-1)/8)) ((s.relay-1)%8) s.index=false ∧
  bit (s.finishWord x) (s.finish%8-1) 4=(!s.last) ∧
  bit (s.finishWord x) (s.finish%8) 4=s.last

def Case (x : Nat) (a b : Bool) :=
  bit (s.outward x a) (s.relay%8) s.index=(a==s.first) ∧
  safe (s.outward x a) (s.relay%8) s.index b ∧
  Ready (s.returnWord x a b) ∧
  accepts (s.arrive x a b) (s.finish%8) ∧
  bit (s.arrive x a b) (s.finish%8) 4=(b==s.last)

def Good (x : Nat) := s.Real x ∧ ∀ a b, s.Case x a b

instance : Decidable s.Order := by unfold Order;infer_instance
instance (x t k : Nat) (a : Bool) : Decidable (safe x t k a) := by unfold safe;infer_instance
instance (x t : Nat) : Decidable (accepts x t) := by unfold accepts;infer_instance
instance (x : Nat) : Decidable (s.Real x) := by unfold Real;infer_instance
instance (x : Nat) (a b : Bool) : Decidable (s.Case x a b) := by unfold Case;infer_instance
instance (x : Nat) : Decidable (s.Good x) := by unfold Good;infer_instance

end Trip
end Rule30.Quick.LampHop
