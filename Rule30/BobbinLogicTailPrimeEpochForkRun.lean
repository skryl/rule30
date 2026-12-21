import Rule30.BobbinLogicTailPrimeEpochForkData

/-!
For long exact replays a full initial prefix needs only the value
track. The clock repeats after three steps. Bits that reach beyond
the checked prefix can be ignored at the end of any batch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


namespace Replay

def fast (b t : Nat) : Nat :=
  let z := (b <<< 2) ||| ((phase (pos t)) >>> 34)
  z ^^^ ((z >>> 1) ||| (z >>> 2))

def trip (b : Nat) := fast (fast (fast b 0) 1) 2

def advance (b : Nat) : Nat → Nat
  | 0 => b
  | k+1 => trip (advance b k)

def All (b : Band) (n : Nat) := ∀j : Nat,j<n → b.mask.testBit j=true

variable {x : Row} {n w t : Nat} {b : Band}

private theorem extended (h : All b n) (k : Nat) (l : k<n+2) :
    (ready b).testBit k=true := by
  match k with
  | 0 => simp [ready,feed,Nat.testBit_or,Nat.testBit_and]
  | 1 =>
    simp [ready,feed,Nat.testBit_or,Nat.testBit_and,show (3:Nat).testBit 1=true by decide]
  | j+2 =>
    rw [ready,feed,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.add_sub_cancel,
        h j (by omega),decide_eq_true (show j+2≥2 by omega)]
    rfl

private theorem All.next (h : All b n) (t : Nat) : All (EpochFork.next t b) n := by
  intro j l
  simp only [EpochFork.next,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight]
  rw [extended h j (by omega),extended h (1+j) (by omega),extended h (2+j) (by omega)]
  rfl

theorem runThree (h : Holds x n w) : Holds (ray x 3) n (trip w) := by
  have full : All (exactBand n w) n := by
    intro j l
    rw [exactBand,Nat.testBit_two_pow_sub_one,decide_eq_true l]
  have e := h.initial.go 3
  have k := e.west
  rw [show 3=0+3*1 by rfl,period,Transit.Wake.start] at k
  refine ⟨k,fun j l => ?_⟩
  exact e.known j (((full.next 0).next 1).next 2 j l)

theorem replay (h : Holds x n w) (t : Nat) : Holds (ray x (3*t)) n (advance w t) := by
  induction t with
  | zero => rw [Nat.mul_zero,Transit.Wake.start];exact h
  | succ t ih =>
    rw [Nat.mul_succ,Carrier.add,advance]
    exact runThree ih

theorem batch {r : Nat} (h : Holds x n w) (e : advance w t%2^n=r) :
    Holds (ray x (3*t)) n r :=
  (replay h t).trim (Nat.le_refl _) e

end Replay
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
