import Rule30.PentaEqualTrioCompute
import Rule30.PentaEqualTrioMovie

/-! All seven nonempty subsets of the three carrier windows give
the correct stationary answer. Erasing all three reverses it.
The empty source input receives no intervention. -/
namespace Rule30.Penta.Equal.Trio
open Rotor.Front.Pair.Compass
open Queue.Flare
open Watched.Control.Motion.Vault (Ray.walk)
open Retry (issue sourceSite)
open Tidepool (Edit)
open Pin.Passage (Verdict)
open TideKernel.Trio (short long)
open TideKernel.Cursor (skip)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
variable {x y f g b : Bool}

def truth (x y f g b : Bool) :=
  if f || g || b then (x==y) else (x != y)

theorem scores (h : (x || y)=true) (f g b : Bool) :
    TideKernel.Trio.result (bits x y <<< 2) (issue x y) (sourceSite x y) 165904 f g b=
      truth x y f g b := by
  cases x <;> cases y
  · contradiction
  · cases f <;> cases g <;> cases b
    · exact right.none
    · exact right.last
    · exact right.middle
    · exact right.tail
    · exact right.first
    · exact right.ends
    · exact right.front
    · exact right.all
  · cases f <;> cases g <;> cases b
    · exact left.none
    · exact left.last
    · exact left.middle
    · exact left.tail
    · exact left.first
    · exact left.ends
    · exact left.front
    · exact left.all
  · cases f <;> cases g <;> cases b
    · exact pair.none
    · exact pair.last
    · exact pair.middle
    · exact pair.tail
    · exact pair.first
    · exact pair.ends
    · exact pair.front
    · exact pair.all

theorem report (h : (x || y)=true) (f g b : Bool) :
    Verdict (trial x y f g b) (truth x y f g b) 10784175 := by
  rw [←scores h]
  exact result _ _ _ _ _

theorem ordinary (x y : Bool) :
    Verdict (trial x y true true true) (x==y) 10784175 := by
  rw [unedited]
  exact Retry.ordinary _ _

theorem survives (h : (x || y)=true) (d : (f || g || b)=true) :
    Verdict (trial x y f g b) (x==y) 10784175 := by
  have q := report h f g b
  rwa [truth,if_pos d] at q

theorem delivered (h : (x || y)=true) (d : (f || g || b)=true) :
    (∃n,Pin.Passage.pair (trial x y f g b) n) ↔ Halts CTS.next CTS.halted (initial x y) := by
  rw [(survives h d).detects,equal];simp

theorem lost (h : (x || y)=true) :
    (∃n,Pin.Passage.pair (trial x y false false false) n) ↔
      ¬Halts CTS.next CTS.halted (initial x y) := by
  rw [(report h false false false).detects,equal];simp [truth]

theorem decisive (h : (x || y)=true) (d : (f || g || b)=true) :
    (∃n,Pin.Passage.pair (trial x y f g b) n) ↔
      ¬∃n,Pin.Passage.pair (trial x y false false false) n := by
  rw [delivered h d,lost h]
  exact ⟨fun p q => q p,Classical.byContradiction⟩

end Rule30.Penta.Equal.Trio
