import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionGrow

/-!
Diagnostic at the first growth instruction. Reassign its control cell
once. Every subsequent zero report changes if that one bit is reversed.
The two orbits are compared at identical positions and times.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Motion
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic.Store
open Rule30.Complexity
open Positive (Plan Pin)

variable {x a : Tape} {f : Code} {n j : Nat} {b : Bool}

theorem Contact.resume (hn : 2≤n) (h : Contact x n b f a j) (u : Bool)
    (l : (f j).allowed 0 u (a j)) :
    LiveAt (steps (paused x n u) 3999) (n+5850)
      (Cursor.next ⟨0,u⟩ (f j) (a j)) f a (j+1) := by
  obtain ⟨p,d⟩ := h.opened hn u
  obtain ⟨v,w⟩ := (f j).step (by omega) p (d.trans (prepared f a j)) l
  obtain ⟨g,y,z⟩ := pass (restore _) (by omega) v.pulses v.mark
    (show drop _ _=tape back (stream f a (j+1)) from w) (unchanged _ _ _)
  rw [show 3999=219+3636+144 by rfl,steps_add,steps_add,
    show n+5850=n+338+5308+204 by omega]
  exact ⟨g,y,z⟩

namespace Input

variable {α : Type}

theorem forceTail (hn : 2≤n) (h : Contact x n b (code ([] : Program α)) a 0)
    (u : Bool) (k : Nat) :
    LiveAt (steps (paused x n u) (3999+4008*k)) (n+5850*(k+1))
      ⟨increase u (k+1),u⟩ (code ([] : Program α)) a (k+1) := by
  have g (j : Nat) : code ([] : Program α) j=grow := stock _ _ (Nat.zero_le _)
  induction k with
  | zero =>
    have e := h.resume hn u (by rw [g];exact always _ _ _)
    rw [g,adjust] at e
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.zero_add] using e
  | succ k ih =>
    have e := ih.step (by omega) (by rw [g];exact always _ _ _)
    rw [g,adjust] at e
    have r : increase u (k+1)+increase u 1=increase u (k+1+1) := by
      unfold increase
      split <;> omega
    simp only [r] at e
    rw [show 3999+4008*(k+1)=3999+4008*k+4008 by omega,steps_add,
      show n+5850*(k+1+1)=n+5850*(k+1)+5850 by omega]
    exact e

theorem choose (a : α → Bool) (u : Tally.Program α) (p : Plan α) :
    Rule30.run (board a u p []) (Flag.origin u p+9) (site u p 0-1)=
      decide (Flag.score a u p=0) := by
  have h := (start a u p []).contact
  change Contact (steps (steps (seed a u p []) 2) (Flag.origin u p)) _ _ _ _ _ at h
  exact h.raw (natural _ _) (by unfold site;omega)

theorem forceReport (a : α → Bool) (u : Tally.Program α) (p : Plan α) (b : Bool) (k : Nat) :
    let v := Rule30.run (board a u p [])
    let e := changed v (Flag.origin u p+9) (site u p 0-1) b
    e (tick u p (k+1)+2499) (site u p (k+1)-1049)=b := by
  have h := (start a u p []).contact
  change Contact (steps (steps (seed a u p []) 2) (Flag.origin u p)) _ _ _ _ _ at h
  have g := forceTail (by unfold Flag.wall;omega) h b k
  have r := (edit (steps (seed a u p []) 2) (Flag.origin u p+9) (Flag.wall u p) b).next
    (3999+4008*k)
  rw [show (↑(Flag.origin u p+9:Nat):Int)-↑(Flag.wall u p+10:Nat)=site u p 0-1 by
    unfold site;omega,steps_add _ (Flag.origin u p) 9,
    show Flag.origin u p+9+(3999+4008*k)=tick u p (k+1) by unfold tick;omega] at r
  refine (g.zero (by unfold Flag.wall;omega) r (atRay u p (k+1))).trans ?_
  cases b <;> simp [increase]

/-- Every later nominal report is reversed, on exactly the same schedule. -/
theorem reversal (a : α → Bool) (u : Tally.Program α) (p : Plan α) (k : Nat) :
    let v := Rule30.run (board a u p [])
    let c := v (Flag.origin u p+9) (site u p 0-1)
    let e := changed v (Flag.origin u p+9) (site u p 0-1) (!c)
    let t := tick u p (k+1)+2499
    let z := site u p (k+1)-1049
    e t z=(!v t z) := by
  dsimp only
  rw [forceReport,choose,report]

end Input
end Field.Pair.Prime.SixPulse.Command.Motion
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
