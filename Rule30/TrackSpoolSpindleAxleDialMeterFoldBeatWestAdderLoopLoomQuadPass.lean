import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadCause

/-!
Read the high bit across the boundary into the low arithmetic channel.
The caller clears the low bit at entry. The six rays above the live
register are unrestricted, as is the continuation after the handoff.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 7300
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 1024

def bridge := Register.pulses "3331032013113"
def chute := Register.pulses "3203"
def pass (p : Stream) := lane bridge (lane chute p)
def channel (h : Bool) : Panel :=
  (((false,false,true,false),true,true,true,true),
    (true,true,true,!h),true,!h,!h,!h)

theorem checked : ∀h a b c d e f,
    bridge.foldl march (pad ⟨false,h⟩ a b c d e f)=channel h := by decide +kernel

theorem slide : ∀h a b c d e f,
    (chute.foldl march (remaining (channel h) a b c d e f)).1=entry false h := by
  decide +kernel

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {h : Bool}

theorem through (g : Slot x t j (pass p) ⟨false,h⟩) :
    Sends x (t+13) (j+6) (lane chute p) ∧ sample x (t+13) (j+6)=channel h := by
  have a : Starts bridge := by intro q;exact ⟨rfl,rfl,rfl⟩
  have k : read8 x t j=low false := congrArg Prod.fst g.data
  obtain ⟨b,u⟩ := openLane (p:=lane chute p) a g.stream k
  have z := sweep b
  rw [g.panel] at z
  exact ⟨u,z.trans (checked _ _ _ _ _ _ _)⟩

theorem exitLane (g : Sends x t j (lane chute p)) (w : sample x t j=channel h) :
    Held x (t+4) (j+6) p h := by
  let z := cat chute p
  have f : port x t (j+2)=D (D z) 0 := by
    rw [port,show j+2-1=j+1 by omega]
    exact Prod.ext (congrArg (fun q:Panel=>q.1.1.1) w)
      (congrArg (fun q:Panel=>q.1.1.2.1) w)
  have k : port x t (j+2+2)=D z 0 := by
    rw [show j+2+2=j+4 by omega,nextPair]
    exact congrArg (fun q:Panel=>pair q.1.1) w
  have b : port x t (j+2+2+2)=z 0 := by
    rw [port,show j+2+2+2-1=j+4+1 by omega,show j+2+2+2=j+4+2 by omega]
    exact Prod.ext (congrArg (fun q:Panel=>q.1.2.1) w)
      (congrArg (fun q:Panel=>q.1.2.2.1) w)
  have s : Sends x t j (D (D (D z))) := g
  obtain ⟨l,d⟩ := (((s.move f).move k).move b).take
  rw [show j+2+2+2=j+6 by omega] at l d
  have u := sweep l
  rw [atSix x t j,w] at u
  exact ⟨d,(congrArg Prod.fst u).trans (slide _ _ _ _ _ _ _)⟩

theorem Slot.down (g : Slot x t j (pass p) ⟨false,h⟩) :
    Held x (t+17) (j+12) p h := by
  obtain ⟨a,b⟩ := through g
  rw [show t+17=t+13+4 by omega,show j+12=j+6+6 by omega]
  exact exitLane a b

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
