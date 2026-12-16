import Rule30.DrumEastHinge
import Rule30.DrumPitchCarryCoordinates

/-! Recovery of the entire supported twenty-site packet including a
fresh pin. The conclusion preserves every unconsumed command. -/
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

def postPlan (b f : Bool) : Bounds :=
  match b,f with
  | false,false => [(222,"33313"),(220,"33331"),(222,"33133"),(224,"33133"),(226,"13333"),(228,"33331"),(230,"33313"),(234,"33133"),(233,"33331"),(235,"31333"),(236,"33331"),(235,"33331"),(234,"33313"),(236,"33313"),(240,"33313"),(239,"33313"),(242,"33133"),(246,"33331"),(249,"33133"),(251,"33313"),(250,"33331"),(249,"33331"),(248,"33133"),(246,"33331"),(245,"33313"),(247,"13333"),(248,"33313"),(250,"33313"),(254,"33331"),(253,"3311311"),(246,"33331"),(246,"33313"),(242,"33331")]
  | false,true => [(227,"33313"),(226,"33331"),(229,"31333"),(230,"33331"),(231,"33331"),(232,"13333"),(233,"33133"),(230,"33331"),(231,"33313"),(231,"33313"),(231,"33331"),(228,"33331"),(229,"33313"),(226,"33331"),(228,"33331"),(226,"33331"),(228,"33331"),(225,"33331"),(225,"33331"),(225,"33331"),(227,"33331"),(227,"33331"),(229,"33331"),(229,"33331"),(227,"33133"),(228,"33331"),(232,"13333"),(234,"33313"),(232,"13333"),(236,"33331"),(236,"33331"),(237,"33331"),(239,"33331")]
  | true,false => [(227,"33313"),(226,"33331"),(229,"31333"),(230,"33331"),(231,"33331"),(232,"13333"),(233,"33133"),(230,"33331"),(231,"33313"),(231,"33313"),(231,"33331"),(228,"33331"),(229,"33313"),(226,"33331"),(228,"33331"),(226,"33331"),(228,"33331"),(225,"33331"),(225,"33331"),(225,"33331"),(227,"33331"),(227,"33331"),(229,"33331"),(229,"33331"),(227,"33133"),(228,"33331"),(232,"13333"),(234,"33313"),(232,"13333"),(236,"33331"),(236,"33331"),(237,"33331"),(239,"33331")]
  | true,true => [(222,"33313"),(220,"33331"),(222,"33133"),(224,"33133"),(226,"13333"),(228,"33331"),(230,"33313"),(234,"33133"),(233,"33331"),(235,"31333"),(236,"33331"),(235,"33331"),(234,"33313"),(236,"33313"),(240,"33313"),(239,"33313"),(242,"33133"),(246,"33331"),(249,"33133"),(251,"33313"),(250,"33331"),(249,"33331"),(248,"33133"),(246,"33331"),(245,"33313"),(247,"13333"),(248,"33313"),(250,"33313"),(254,"33331"),(253,"3311311"),(246,"33331"),(246,"33313"),(242,"33331")]

theorem receiveCheck : ∀ b f,
    check 20 (Carry.feed true (xor b f)) finish (postPlan b f) 223 (result b f)=true := by
  decide +kernel

def script (m : Nat) := delay m ++ route
def prior (x : Row) (m : Nat) := frame x (3*blocks m+11)
def receive (x : Row) (m : Nat) (f : Bool) := frame (beyond (prior x m) f) 33

variable {x : Row} {ys : List Nat} {b : Bool} {m : Nat}

theorem transfer (h : Held x (script m++ys) 228 (start b)) (f : Bool) :
    run (prior x m) 10 218=b ∧ Held (receive x m f) ys 20 (Carry.feed true (xor b f)) := by
  rw [script,List.append_assoc] at h
  have e := approachReady (ready m h)
  rw [← frame_add] at e
  obtain ⟨s,y⟩ := transit e f
  exact ⟨s,y.pass safeFinish (receiveCheck b f)⟩

theorem free (x : Row) (m : Nat) : receive x m false=frame x (3*entry m) := by
  rw [receive,normal,prior,← frame_add,← frame_add]
  congr 1

end Rule30.DrumEast.Connect
