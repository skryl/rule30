import Rule30.DrumEastFifoRun

/-! At the first pin the second input survives 553 sites to its
east. Both possible first inputs then merge. A literal moving source
cell controls the second pin and all later copies. -/
namespace Rule30.DrumEast.Fifo
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
open DrumPitch
open DrumMirror.Rail (shift shifted)
open Dual (firstBlock)

open Rotor.Front.Pulse (eventuallyRepeats)

def tick (m : Nat) := 4212+780*m
def site (m : Nat) := -1832-360*(m:Int)
def invert (x : Row) (m : Nat) := toggle (run x (tick m)) (site m)

theorem locations (m : Nat) :
    39*firstBlock m=2730+780*m ∧ -1-18*(firstBlock m:Int) = -1261-360*(m:Int) ∧
    39*crossing m=tick m ∧ 112-18*(crossing m:Int)=site m ∧
    39*entry m=4485+780*m ∧ -1-18*(entry m:Int)=site m-239 := by
  unfold entry crossing firstBlock tick site
  omega

variable (p : Carry.Policy) (n m : Nat) (a b : Bool) (tail : Row)

theorem pending : run (row p n m a b tail) (2730+780*m) (-708-360*(m:Int))=b := by
  have h := ((onFirst p n m a b tail) 564 (by decide)).symm.trans (display a b).2.1
  rw [Carry.stage,show 39*firstBlock m=2730+780*m by unfold firstBlock;omega,
      show (0:Int)+(564:Nat)-12-18*(firstBlock m:Int) = -708-360*(m:Int)
        by unfold firstBlock;omega] at h
  exact h

theorem stillHidden :
    Packet.Has (Carry.stage (row p n m a b tail) (firstBlock m)) 0 553 (middle a false) :=
  (onFirst p n m a b tail).replace (by decide) (display a b).2.2

theorem launch : run (row p n m a b tail) (tick m) (site m)=b := by
  have h := ((onRay p n m a b tail) 124 (by decide)).symm.trans (source b).1
  rw [Carry.stage,(locations m).2.2.1,
    show (0:Int)+(124:Nat)-12-18*(crossing m:Int)=site m by have := locations m;omega] at h
  exact h

theorem inverted (x : Row) (m : Nat) : rewrite (Carry.stage x (crossing m)) true=
    shift (invert x m) (12+18*(crossing m:Int)) := by
  funext i
  rw [rewrite,if_pos rfl,toggle,Carry.stage,shift,invert,toggle,(locations m).2.2.1,
    show i-12-18*(crossing m:Int)=i-(12+18*(crossing m:Int)) by omega]
  have := locations m
  split <;> split <;> first | rfl | omega

theorem causal :
    run (invert (row p n m a b tail) m) 273 (site m-239)=(!b) := by
  have e := (fromRay p n m a b tail true).arrival
  rw [Carry.stepBy,Recurrent.frame,inverted,shifted] at e
  rw [show (11:Int)-6*(↑(3*7:Nat))-(12+18*(crossing m:Int))=
    site m-239 by have := locations m;omega] at e
  simpa only [Bool.xor_true] using e

theorem periodic (u d : Nat) (hd : 0<d) (cycle : ∀j, u≤j → p (j+d)=p j) :
    eventuallyRepeats (row p n m a b tail) :=
  Dual.westRepeats p n true b (live p n m a b tail) u d hd cycle

theorem repeated (j : Nat) :
    Penta.Tern.pin (row Connect.keep n m a b tail) (entry m+Carry.due n j)=b := by
  have e := (live Connect.keep n m a b tail).epoch j
  rw [Connect.fixedPair] at e
  rw [← Carry.pinAt,Connect.stage_add]
  exact e.arrival

end Rule30.DrumEast.Fifo
