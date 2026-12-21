import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayNorLayout

/-!
The data index at the first selected gate is the quotient of the
computed score. Its result controls the next NOR, and the same
rule applies at every later visit, including after the last input.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Nor.Initial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Complexity
open Positive (Plan Pin)
open Command.Start (lookup)

variable {α : Type}

def time (a : α → Bool) (u : Tally.Program α) (j : Nat) := origin a u+768*j
def place (a : α → Bool) (u : Tally.Program α) (j : Nat) := site a u-324*↑(j:Nat)
def index (a : α → Bool) (u : Tally.Program α) (j : Nat) := Tally.total a u/27+j

theorem frames (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    Frames (Rule30.run (board a u p)) (origin a u) (steps (seed a u p) (2+origin a u)) := by
  rw [steps_add]
  exact natural _ _

theorem visit (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    Ready (steps (steps (seed a u p) 2) (time a u j)) (ray (wall u) (count a u)+1092*j)
      (state a p (index a u j)) (data a u p) (count a u/27+j) := by
  have h := Ready.repeat (rayRoom a u) (arrive a u p) j
  rw [suffix,steps_add (seed a u p) 2,←steps_add] at h
  exact h

theorem atRay (a : α → Bool) (u : Tally.Program α) (j : Nat) :
    (time a u j:Int)-↑(ray (wall u) (count a u)+1092*j:Nat)=place a u j := by
  have d := (date a u).2
  unfold time place
  omega

theorem control (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    Rule30.run (board a u p) (time a u j+9) (place a u j-1)=state a p (index a u j) :=
  (visit a u p j).read (natural _ _) (atRay a u j)

theorem run (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    Feedback (Rule30.run (board a u p)) (time a u j) (place a u j)
      (state a p (index a u j)) (Positive.load a (lookup p (index a u j))) := by
  have f := Ready.execute (rayRoom a u) (arrive a u p) (frames a u p) (date a u).2 j
  rw [suffix,selected] at f
  exact f

/-- The output of j is exactly the live physical operand used by j+1. -/
theorem handoff (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j : Nat) :
    let v := Rule30.run (board a u p)
    let t := time a u j
    let z := place a u j
    let y := v (t+471) (z-198)
    let d := Positive.load a (lookup p (index a u (j+1)))
    v (t+777) (z-325)=y ∧
    v (t+1239) (z-522)=(!(y || d)) ∧
    (Pulse v (t+468) (z-189) ↔ y=true) := by
  intro v t z y d
  have f := run a u p j
  have h : v (t+777) (z-325)=y := f.control.trans f.raw.symm
  have g := (run a u p (j+1)).raw
  have k := control a u p (j+1)
  have lt : time a u (j+1)=t+768 := by unfold t time;omega
  have lz : place a u (j+1)=z-324 := by unfold z place;omega
  rw [lt,lz,show z-324-1=z-325 by omega] at k
  rw [truth,lt,lz,show z-324-198=z-522 by omega,←k] at g
  refine ⟨h,?_,f.signal.trans (by unfold y v t z;rw [f.raw])⟩
  rw [←h]
  exact g

/-- In the companion experiment the returned cell is reversed once.
Its influence persists precisely through a run of low data. -/
theorem influence (a : α → Bool) (u : Tally.Program α) (p : Plan α) (j k : Nat) :
    let v := Rule30.run (board a u p)
    let t := time a u j
    let z := place a u j
    let e := changed v (t+777) (z-325) (!v (t+777) (z-325))
    let T := time a u (j+1+k)+471
    let w := place a u (j+1+k)-198
    e T w ≠ v T w ↔ ∀l≤k,Positive.load a (lookup p (index a u (j+1+l)))=false := by
  dsimp only
  have h := sensitivity (by omega) (visit a u p (j+1)) (atRay a u (j+1)) k
  rw [show time a u (j+1)+9=time a u j+777 by unfold time;omega,
      show place a u (j+1)-1=place a u j-325 by unfold place;omega,
      show time a u (j+1)+768*k=time a u (j+1+k) by unfold time;omega,
      show place a u (j+1)-324*↑k=place a u (j+1+k) by unfold place;omega] at h
  apply h.trans
  exact forall_congr' fun l => forall_congr' fun _ => by
    rw [Nat.add_assoc,selected]
    rfl

end Field.Pair.Prime.SixPulse.Command.Nor.Initial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
