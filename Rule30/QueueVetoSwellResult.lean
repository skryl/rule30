import Rule30.QueueVetoSwellOrder

/-! The same ordinary Rule 30 evolution has an unbounded moving
queue interpretation and a local stationary alarm. No pulse,
clock or state is supplied to the detector beyond the six bits. -/
namespace Rule30.QueueVeto.Swell
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Guard guard neighborhood)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Watch
  (Plan outside path flip word sensor switched good result First mark heard silence contact)
open Rule30.Penta.Match.Tide renaming Lane → TapeLane
open Rule30.TideKernel.Watch (tone mode)

def alarm (x : Row) := heard (fun n => run x n 6)

variable (a b : Bool)

theorem layout :
    (∀x<0,row a b x=bit (135+x)) ∧
    (∀x≥(40:Int),row a b x=false) := by
  refine ⟨?_,blank a b⟩
  intro x h
  rw [row,Tidepool.input,if_pos h]

theorem exactAlarm : alarm (row a b) ↔ Halts CTS.next CTS.halted (initial a b) := by
  rw [alarm,←ordinary,truth,halts]
  simp [expected]

theorem silent (h : answer a b=false) (t : Nat) : run (row a b) t 6=tone t := by
  have g := quiet a b false false (by simpa [expected]) t
  rwa [ordinary] at g

theorem firstReport (h : answer a b=true) :
    First (fun n => run (row a b) n 6) (report a b false) ∧
    tickAt a b (endRank a b)+5<report a b false := by
  have g := first a b false false (by simpa [expected])
  rw [ordinary] at g
  exact ⟨g,afterEmpty a b h⟩

theorem sameUntilEmpty (h : answer a b=true) (n : Nat)
    (l : n≤tickAt a b (endRank a b)) : run (row a b) n 6=tone n := by
  have g := afterEmpty a b h
  have w := earlier a b false false (by simpa [expected]) n (by omega)
  rwa [ordinary] at w

theorem integrated :
    (alarm (row a b) ↔ Halts CTS.next CTS.halted (initial a b)) ∧
    (∀k,tape a b k≠[] →
      run (row a b) (tickAt a b k) (rank a b k+↑(tickAt a b k))=
        (tape a b k).head?.getD false) ∧
    (¬alarm (row a b) → ∀n,n+8≤11*(tape a b (n+2)).length ∧ n<tickAt a b n) ∧
    (alarm (row a b) →
      First (fun t => run (row a b) t 6) (report a b false) ∧
      tape a b (endRank a b)=[] ∧ tickAt a b (endRank a b)+5<report a b false) := by
  refine ⟨exactAlarm a b,heads a b,?_,?_⟩
  · intro g
    have h : answer a b=false := by
      cases p : answer a b
      · rfl
      exact False.elim (g ((exactAlarm a b).mpr ((halts a b).mpr p)))
    exact fun n => ⟨liveGrowth a b h n,later a b h n⟩
  intro g
  have h := (halts a b).mp ((exactAlarm a b).mp g)
  exact ⟨(firstReport _ _ h).1,(finalTape _ _ h).1,afterEmpty _ _ h⟩

end Rule30.QueueVeto.Swell
