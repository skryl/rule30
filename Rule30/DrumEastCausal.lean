import Rule30.DrumEastInstall

/-! Literal launch time and location. The receiver after an ordinary
run or a one-site intervention sees a full Carry.Live interface. -/
namespace Rule30.DrumEast.Connect
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
open DrumPitch
open DrumMirror.Rail (shift shifted)

open Recurrent (translate)

def time (m : Nat) := 348+390*m
def site (m : Nat) := 50-180*(m:Int)
def anchor (m : Nat) := 12+18*(entry m:Int)
def reroute (x : Row) (m : Nat) := toggle (run x (time m)) (site m)
def altered (x : Row) (m : Nat) : Row := fun i => run (reroute x m) 432 (i-anchor m)

theorem geometry (m : Nat) :
    39*entry m=time m+432 ∧ -1-18*(entry m:Int)=site m-411 := by
  unfold entry time blocks site;omega

variable (p : Carry.Policy) (n m : Nat) (b : Bool) (tail : Row)

theorem alignment (i : Int) :
    run (prior (layout p n m b tail) m) 10 i=
      run (row p n m b tail) (time m) (i-(218-site m)) := by
  unfold prior Recurrent.frame
  rw [translate,← run_add,row,shifted]
  unfold blocks time site
  congr 1 <;> omega

theorem launch : run (row p n m b tail) (time m) (site m)=b := by
  have e := (transfer (installed p n m b tail 0) false).1
  rw [alignment,show 218-(218-site m)=site m by omega] at e
  exact e

theorem difference : compare (prior (layout p n m b tail) m) true=
    shift (reroute (row p n m b tail) m) (218-site m) := by
  funext i
  rw [compare,if_pos rfl,toggle,alignment,shift,reroute,toggle]
  split <;> split <;> first | rfl | omega

theorem comparison : receive (layout p n m b tail) m true=altered (row p n m b tail) m := by
  funext i
  unfold receive Recurrent.frame beyond
  rw [translate,← run_add,difference,shifted,altered]
  unfold site anchor entry blocks
  congr 1 <;> omega

theorem causal : Carry.Live p n 0 (altered (row p n m b tail) m) true (!b) := by
  have e := connected p n m b tail true
  rw [comparison] at e
  simpa using e

theorem restored : Penta.Tern.pin (row p n m b tail) (entry m)=b ∧
    Penta.Tern.holds (row p n m b tail) (entry m) (Penta.Tern.phase true) := by
  rw [← Carry.pinAt,Carry.display]
  exact ⟨(live p n m b tail).arrival,(live p n m b tail).packet⟩

theorem reversed : run (reroute (row p n m b tail) m) 432 (site m-411)=(!b) := by
  have a := (causal p n m b tail).arrival
  rw [altered,anchor,show 11-(12+18*(entry m:Int))=site m-411 by have := geometry m;omega] at a
  exact a

end Rule30.DrumEast.Connect
