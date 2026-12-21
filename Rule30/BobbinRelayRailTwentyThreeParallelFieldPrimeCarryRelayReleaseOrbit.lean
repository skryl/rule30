import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayReleaseLayout
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayView

/-!
Ordinary cell observations. The strobe site is low at departure,
receives the unit-weight formula result on the next tick, and reports
the second update two ticks later. Forcing only the intermediate cell
replaces the operand of both updates on the diagnostic trajectory.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Release
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x a s : Tape} {n i j k l m r t : Nat} {b d u : Bool}

variable {q f : Bool} {v : Nat → Row} {z : Int}

structure Results (v : Nat → Row) (t : Nat) (z : Int) (q b d f : Bool) : Prop where
  control : v (t+1) (z-1)=b
  first : v (t+2) (z-2)=write q b d f
  second : v (t+3) (z-1)=follow q b d f

theorem Passed.record (h : Passed x n q b d f) (e : Frames v (t+1) x)
    (p : (t:Int)-↑n=z) : Results v t z q b d f := by
  constructor
  · rw [show z-1=↑(t+1:Nat)-↑(n+2:Nat) by omega]
    exact (e 0 _).trans h.data
  · rw [show z-2=↑(t+2:Nat)-↑(n+4:Nat) by omega]
    exact (e 1 _).trans h.step.1
  rw [show z-1=↑(t+3:Nat)-↑(n+4:Nat) by omega]
  exact (e 2 _).trans h.step.2

namespace Initial
open Rule30.Complexity
open Rule30.Pulse.Five (Formula)
open Positive (Pin)
variable {α : Type} {f : Bool}

theorem strobe (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool) :
    let v := Rule30.run (board a u r d f)
    let t := start a u r
    let z := site a u r
    v t z=r.eval a ∧ v t (z-1)=false ∧ v (t+1) z=true ∧
    v t (z-2)=false ∧ v t (z-3)=(!d) ∧
    v t (z-4)=stored (parity (Tally.total a u)) d f := by
  intro v t z
  have h := opened a u r d f
  have e : Frames v t (steps (clip a (program u r) d f) t) := natural _ _
  have l : (t:Int)-↑(ray u r)=z := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [←l];exact (e 0 _).trans h.release
  · rw [show z-1=↑t-↑(ray u r+1:Nat) by omega];exact (e 0 _).trans h.strobe
  · rw [show z=↑(t+1:Nat)-↑(ray u r+1:Nat) by omega];exact (e 1 _).trans h.rise
  · rw [show z-2=↑t-↑(ray u r+2:Nat) by omega];exact (e 0 _).trans h.clear
  · rw [show z-3=↑t-↑(ray u r+3:Nat) by omega];exact (e 0 _).trans h.select
  rw [show z-4=↑t-↑(ray u r+4:Nat) by omega];exact (e 0 _).trans h.target

theorem run (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool) :
    Results (Rule30.run (board a u r d f)) (start a u r) (site a u r)
      (parity (Tally.total a u)) (r.eval a) d f := by
  exact (opened a u r d f).pass.record (natural _ _) rfl

theorem force (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f b : Bool) :
    Results (changed (Rule30.run (board a u r d f)) (start a u r+1) (site a u r-1) b)
      (start a u r) (site a u r) (parity (Tally.total a u)) b d f := by
  have l : 8≤ray u r := by unfold ray;omega
  have e := Command.edit (clip a (program u r) d f) (start a u r+1) (ray u r-8) b
  rw [show (↑(start a u r+1:Nat):Int)-↑(ray u r-8+10:Nat)=site a u r-1 by
    unfold site;omega] at e
  exact ((opened a u r d f).pass.edit l b).record e rfl

theorem acts (a : α → Bool) (u : Tally.Program α) (r : Formula α) (d f : Bool) :
    let v := Rule30.run (board a u r d f)
    let t := start a u r
    let z := site a u r
    let w := changed v (t+1) (z-1) (!v (t+1) (z-1))
    (w (t+2) (z-2)≠v (t+2) (z-2) ↔ d=true) ∧
    w (t+3) (z-1)=(!v (t+3) (z-1)) := by
  dsimp only
  have h := run a u r d f
  rw [h.control,(force a u r d f _).first,h.first,
    (force a u r d f _).second,h.second]
  cases parity (Tally.total a u) <;> cases r.eval a <;> cases d <;> cases f <;> decide

end Initial
end Field.Pair.Prime.SixPulse.Command.Release

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
