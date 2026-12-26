import Rule30.SuccinctWestCubeCounterTripleAlarm
import Rule30.GridRevisitMajorityHigherScanBreak

/-! Two moving-pair tests and one stationary detector on a single
orbit. The command break controls a signed update. A second test
takes the product of the two commands and changes the target. -/
namespace Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
open Rule30.Grid.Revisit.Majority.Higher.Lever.Sweep
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
set_option Elab.async false
set_option maxHeartbeats 6800000
set_option maxRecDepth 14000
attribute [local irreducible] Rule30.run

variable {x : Row} {k : Nat} {up q c : Bool}

theorem before (h : Ready x (-90957) up q c) :
    Patch.read (run x 90955) 1=(true,!(up && q)) := by
  have a : ∀up q c,(evolve (near up q c) 33).testBit 3=true ∧
      (evolve (near up q c) 33).testBit 4=(!(up && q)) := by decide +kernel
  exact Prod.ext ((last h 33 2 (by decide) (by decide)).trans (a up q c).1)
    ((last h 33 3 (by decide) (by decide)).trans (a up q c).2)

theorem generated (h : Ready x (left k) up q c) :
    Patch.Break (run x (date k-1)) 1 ↔ (up && q)=true := by
  have a := arrive h
  have z : Patch.read (run (run x (140509184*k)) 90956) 0=(up && q,up && q) :=
    Prod.ext (contact a).2.1 (contact a).2.2
  rw [Patch.Break,←run_add,show date k-1+1=140509184*k+90956 by unfold date;omega,
    show date k-1=140509184*k+90955 by unfold date;omega,show (1:Int)-1=0 by decide,
    run_add,run_add,before a,z]
  cases up <;> cases q <;> decide +kernel

def command (x : Row) (k : Nat) := Patch.Break (run x (140509184*k+30610)) (-60333)

theorem pulse (h : Ready x (left k) up q c) :
    ¬Patch.Break (run x (140509184*k+30608)) (-60331) ∧
    ¬Patch.Break (run x (140509184*k+30609)) (-60332) ∧
    (command x k ↔ q=true) ∧ run x (140509184*k+30611) (-60334)=q := by
  have a := packet (arrive h)
  have z := beats a
  rw [command,run_add,run_add,run_add,run_add]
  exact ⟨z.1,z.2.1,z.2.2.1,output a⟩

theorem arithmetic (h : Ready x (left k) up q c) :
    Register (run x (140509184*k+548864)) 457919 up q (add 0 (amount up q)) := by
  rw [run_add]
  exact step (packet (arrive h))

theorem linked (h : Ready x (left k) up q c) :
    let event := Patch.Break (run x (date k-1)) 1
    (event ↔ up=true ∧ command x k) ∧
    (event ↔ run x (date k+1) 0≠c) ∧
    (¬event ↔ Dock.alarm.fires (run x (date k))) := by
  dsimp only
  rw [generated h,(pulse h).2.2.1,(report h).1,(report h).2]
  cases up <;> cases q <;> cases c <;> decide +kernel

theorem decision (k : Nat) (up q c : Bool) :
    let x := board k up q c
    (Dock.alarm.eventually x ↔ ¬(Patch.Break (run x (date k-1)) 1 ∧ c=false)) ∧
    run x (date k+1) 0=(c ^^ (up && run x (140509184*k+30611) (-60334))) ∧
    Register (run x (140509184*k+548864)) 457919 up q (add 0 (amount up q)) := by
  dsimp only
  have a := start k up q c
  rw [alarm,generated a,(pulse a).2.2.2]
  refine ⟨?_,(report a).2,arithmetic a⟩
  cases up <;> cases q <;> cases c <;> decide

end Rule30.Succinct.West.Wave.Cube.Counter.Six.Triple
