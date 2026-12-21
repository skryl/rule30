import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagLayout

/-!
The generated count physically controls the first NOR on a fixed
schedule. Each result becomes the live control of the next NOR. The
optional one-cell intervention has a separate statement and is absent
from every natural execution theorem.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Flag
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Complexity
open Positive (Plan Pin)
open Start (lookup)

variable {α : Type}

def state (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (j : Nat) :=
  Nor.acc (data a q) 0 (decide (score a u p=0)) j

theorem state_succ (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (j : Nat) :
    state a u p q (j+1)=(!(state a u p q j || Positive.load a (lookup q j))) := by
  rw [state,Nor.acc,Nor.truth,Nat.zero_add]
  rfl

def time (u : Tally.Program α) (p : Plan α) (j : Nat) := origin u p+768*j
def place (u : Tally.Program α) (p : Plan α) (j : Nat) : Int :=
  ↑(origin u p)-↑(wall u p)-324*↑j

theorem arrive (a : α → Bool) (u : Tally.Program α) (p q : Plan α) :
    Nor.Ready (steps (steps (seed a u p q) 2) (origin u p))
      (wall u p) (decide (score a u p=0)) (data a q) 0 := by
  rw [←steps_add,show 2+origin u p=120*(84+age u p)+720 by unfold origin;omega]
  exact start (room u p) (shape a u p) (launch a u p) (data a q)

theorem visit (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (j : Nat) :
    Nor.Ready (steps (steps (seed a u p q) 2) (time u p j))
      (wall u p+1092*j) (state a u p q j) (data a q) j := by
  have h := Nor.Ready.repeat (by unfold wall;omega) (arrive a u p q) j
  rw [Nat.zero_add,←steps_add] at h
  exact h

theorem atRay (u : Tally.Program α) (p : Plan α) (j : Nat) :
    (time u p j:Int)-↑(wall u p+1092*j:Nat)=place u p j := by
  unfold time place
  omega

theorem control (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (j : Nat) :
    Rule30.run (board a u p q) (time u p j+9) (place u p j-1)=state a u p q j :=
  (visit a u p q j).read (natural _ _) (atRay u p j)

theorem run (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (j : Nat) :
    Nor.Feedback (Rule30.run (board a u p q)) (time u p j) (place u p j)
      (state a u p q j) (Positive.load a (lookup q j)) := by
  have h := Nor.Ready.execute (by unfold wall;omega) (arrive a u p q) (natural _ _) rfl j
  rw [Nat.zero_add] at h
  exact h

/-- The first control is the zero test. With a low first data bit
the result reports positivity at a fixed spacetime position. -/
theorem decision (a : α → Bool) (u : Tally.Program α) (p q : Plan α) :
    let v := Rule30.run (board a u p q)
    let t := time u p 0
    let z := place u p 0
    v (t+9) (z-1)=decide (score a u p=0) ∧
    v (t+471) (z-198)=(decide (0<score a u p) && !Positive.load a (lookup q 0)) := by
  refine ⟨control a u p q 0,(run a u p q 0).raw.trans ?_⟩
  rw [Nor.truth,state,Nor.acc]
  by_cases e : score a u p=0
  · rw [decide_eq_true e,decide_eq_false (by omega : ¬0<score a u p)]
    rfl
  rw [decide_eq_false e,decide_eq_true (by omega : 0<score a u p)]
  rfl

theorem handoff (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (j : Nat) :
    let v := Rule30.run (board a u p q)
    let t := time u p j
    let z := place u p j
    let y := v (t+471) (z-198)
    let d := Positive.load a (lookup q (j+1))
    v (t+777) (z-325)=y ∧
    v (t+1239) (z-522)=(!(y || d)) ∧
    (Pulse v (t+468) (z-189) ↔ y=true) := by
  intro v t z y d
  have f := run a u p q j
  have h : v (t+777) (z-325)=y := f.control.trans f.raw.symm
  have g := (run a u p q (j+1)).raw
  have k := control a u p q (j+1)
  have lt : time u p (j+1)=t+768 := by unfold t time;omega
  have lz : place u p (j+1)=z-324 := by unfold z place;omega
  rw [lt,lz,show z-324-1=z-325 by omega] at k
  rw [Nor.truth,lt,lz,show z-324-198=z-522 by omega,←k] at g
  refine ⟨h,?_,f.signal.trans (by unfold y v t z;rw [f.raw])⟩
  rw [←h]
  exact g

/-- Reverse the live control once, including the option j=0 for the
generated zero flag itself. The difference propagates exactly while
all subsequent data bits remain low. -/
theorem influence (a : α → Bool) (u : Tally.Program α) (p q : Plan α) (j k : Nat) :
    let v := Rule30.run (board a u p q)
    let t := time u p j
    let z := place u p j
    let e := changed v (t+9) (z-1) (!v (t+9) (z-1))
    let T := time u p (j+k)+471
    let w := place u p (j+k)-198
    e T w ≠ v T w ↔ ∀l≤k,Positive.load a (lookup q (j+l))=false := by
  dsimp only
  have h := Nor.sensitivity (by unfold wall;omega) (visit a u p q j) (atRay u p j) k
  rw [show time u p j+768*k=time u p (j+k) by unfold time;omega,
      show place u p j-324*↑k=place u p (j+k) by unfold place;omega] at h
  exact h

end Field.Pair.Prime.SixPulse.Command.Flag
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
