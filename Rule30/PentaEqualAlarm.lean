import Rule30.PentaEqualInstall
import Rule30.PentaEqualCompute
import Rule30.FlareTidepoolMovie

/-! The same site-2 detector works for every two-bit input.
All nonempty generated heads are high. A flip changes whether the
clock breaks in opposite directions depending on the surrounding data. -/
namespace Rule30.Penta.Equal
open Rotor.Front.Pair.Compass
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
open Bridge (q stepSize)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 300000
variable {x y : Bool}
open Queue.Flare
open Rule30.TideKernel
open Pin.Passage (movie pair Verdict)

theorem natural (x y : Bool) : Tidepool.sample (data x y) 145708=(x==y) := by
  have g := Match.Tide.cursorResult (Tidepool.pool _) (lane x y) false (recovery x y) (by decide)
  have l := (recovery x y).early
  rw [Match.Tide.modified,if_neg (by decide),←run_add,Nat.add_sub_of_le (by omega)] at g
  rw [Tidepool.sample,g]
  cases x <;> cases y
  · exact zero.original
  · exact right.original
  · exact left.original
  exact both.original

theorem toggled (h : (x || y)=true) :
    Tidepool.edited (data x y) 145708 (whenAt x y) (whereAt x y)=(x != y) := by
  have g := Match.Tide.cursorResult (Tidepool.pool _) (lane x y) true (recovery x y) (by decide)
  rw [Match.Tide.modified,if_pos rfl] at g
  rw [Tidepool.edited,g]
  cases x <;> cases y
  · contradiction
  · exact right.flipped
  · exact left.flipped
  exact both.flipped

def intervened (x y : Bool) := movie (row x y) (epoch x y 2) (position x y 2+shift)

theorem ordinary (x y : Bool) : Verdict (fun v => run (row x y) v 2) (x==y) 9471545 := by
  have h := Tidepool.movieRecord (data x y) openAt
  rw [natural,geometry.2.2.2] at h
  exact h

theorem flipped (h : (x || y)=true) : Verdict (intervened x y) (x != y) 9471545 := by
  have e := (recovery x y).movie (data x y)
  rw [toggled h,point h,geometry.2.2.2,whenAt,if_pos h] at e
  exact e

theorem alarm (x y : Bool) :
    Column.detects (row x y) ↔ Halts CTS.next CTS.halted (initial x y) := by
  rw [row,Tidepool.detects _ openAt,natural,equal]
  simp

theorem toggle (h : (x || y)=true) :
    (∃v,pair (intervened x y) v) ↔ Halts CTS.next CTS.halted (changed x y) := by
  rw [(flipped h).detects,counterfactual h]
  simp

theorem causal (h : (x || y)=true) :
    run (row x y) (epoch x y 2) (position x y 2+shift)=true ∧
    Verdict (fun v => run (row x y) v 2) (x==y) 9471545 ∧
    Verdict (intervened x y) (x != y) 9471545 ∧
    ((∃v,pair (intervened x y) v) ↔ ¬Column.detects (row x y)) := by
  refine ⟨generated h,ordinary x y,flipped h,?_⟩
  rw [toggle h,counterfactual h,alarm,equal]

end Rule30.Penta.Equal
