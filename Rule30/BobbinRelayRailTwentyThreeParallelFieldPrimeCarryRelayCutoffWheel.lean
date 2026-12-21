import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCutoffDuplex

/-!
A finite clock certificate. Two words advance together, and
three counters remember the last usable load in each class
modulo three. These counters are part of the proof checker only.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 65536

namespace Field.Pair.Prime.SixPulse.Command.Cutoff
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)
open Horizon

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

namespace Duplex

def calibrated (u v : Nat) :=
  let x := load u
  let y := load v
  (x % 2^27 == y % 2^27) && (x.testBit 27) && (!y.testBit 27) &&
    (!x.testBit 28) && (!y.testBit 28)

structure Wheel where
  lo : Nat
  hi : Nat
  lag : Nat
  mid : Nat
  tail : Nat
  deriving DecidableEq

namespace Wheel
def start : Wheel := ⟨home false,home true,0,0,0⟩
def age (s : Wheel) := if calibrated s.lo s.hi then 0 else s.lag+1
def move (s : Wheel) : Wheel := ⟨spin s.lo,spin s.hi,s.mid,s.tail,s.age⟩
def walk (s : Wheel) : Nat → Wheel
  | 0 => s
  | i+1 => (s.walk i).move
def check (z : Wheel) : Nat → Wheel → Bool
  | 0,s => decide (s=z)
  | i+1,s => decide (s.age≤53) && check z i s.move

structure Batch (s : Wheel) (k : Nat) (t : Wheel) : Prop where
  done : s.walk k=t
  close : ∀j<k,(s.walk j).age≤53

variable {s z y : Wheel}

theorem walk_add (s : Wheel) (i j : Nat) : s.walk (i+j)=(s.walk i).walk j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,walk,walk,ih]

theorem spinAt (s : Wheel) (j : Nat) :
    (s.walk j).lo=turn s.lo j ∧ (s.walk j).hi=turn s.hi j := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih => simp only [walk,move,turn,ih.1,ih.2,true_and]

theorem verify (h : check z k s=true) : Batch s k z := by
  induction k generalizing s with
  | zero => exact ⟨of_decide_eq_true h,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨d,c⟩ := ih h.2
    constructor
    · rw [Nat.add_comm k,walk_add]
      exact d
    intro j l
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [Nat.add_comm j,walk_add]
      exact c j (by omega)

theorem Batch.thenDo (a : Batch s k y) (b : Batch y j z) : Batch s (k+j) z := by
  constructor
  · rw [walk_add,a.done,b.done]
  intro i l
  by_cases q : i<k
  · exact a.close i q
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt q)
  rw [walk_add,a.done]
  exact b.close i (by omega)

end Wheel
end Duplex

end Field.Pair.Prime.SixPulse.Command.Cutoff
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
