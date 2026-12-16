import Rule30.DrumEastLampOrbit

/-! The block-2 Pitch lamp itself controls its lane through the eastern
write port. A change leaves every subsequent other-lane pin untouched. -/
namespace Rule30.DrumEast.Lamp
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 24000000
open Fifo (choose)
open Roll (plain safePlain)

open Roll (front atSame)
open Recurrent (translate)
open DrumMirror.Rail (shift shifted)

def invert (x : Row) (j : Nat) := toggle (run x (lightTime j)) (lightSite j)
def offset (j : Nat) := 4836+3960*(j:Int)

variable (a b : Bool) (tail : Row) (j : Nat)

theorem oneLamp : invert (row a b tail) j=Penta.Tern.invert (row a b tail) (block j+2) := by
  rw [invert,Penta.Tern.invert]
  have u : lightTime j=39*(block j+2)+8 := by unfold lightTime block;omega
  rw [u,show lightSite j = -1-18*(↑(block j+2:Nat)) by unfold lightSite block;omega]

theorem intervention : trial (frame (epoch (base a b tail) j) 51) true=
    shift (invert (row a b tail) j) (1668+3960*(j:Int)) := by
  funext i
  rw [trial,if_pos rfl,toggle,alignment,shift,invert,toggle]
  unfold lightSite
  split <;> split <;> first | rfl | omega

theorem reaches : contact (epoch (base a b tail) j) true=
    shift (run (invert (row a b tail) j) 6856) (offset j) := by
  funext i
  unfold contact frame exit
  rw [translate,← run_add]
  have h := intervention a b tail j
  unfold frame at h
  rw [h,shifted,shift]
  unfold offset
  exact atSame (by omega) (by omega)

theorem changedPort :
    run (invert (row a b tail) j) 6856 (writeSite j)=(!front a b j) := by
  have e := (active a b tail j).port true
  rw [reaches,shift,Bool.xor_true,show 517-offset j=writeSite j by unfold offset writeSite;omega] at e
  exact e

theorem afterLamp :
    next (epoch (base a b tail) j) true =
    shift (run (invert (row a b tail) j) 7909) (5322+3960*(j:Int)) := by
  funext i
  rw [next,frame,reaches,shifted,← run_add,shift]
  unfold offset
  exact atSame (by omega) (by omega)

theorem reread (k : Nat) :
    let z := invert (row a b tail) j
    run z (8494+17160*k) (site (j+1+2*k))=front b a j ∧
    run z (17074+17160*k) (site (j+2+2*k))=(!front a b j) := by
  dsimp only
  have h := ((active a b tail j).transfer true).pairs k
  have s := h.pin
  have t := h.advance.pin
  rw [← frame_add,frame,afterLamp,shifted,← run_add] at s
  rw [← frame_add,← frame_add,frame,afterLamp,shifted,← run_add,Bool.xor_true] at t
  refine ⟨Eq.trans ?_ s,Eq.trans ?_ t⟩
  · unfold site
    exact atSame (by omega) (by omega)
  unfold site
  exact atSame (by omega) (by omega)

theorem overwriteAtPort {x : Row} {u v : Bool} (h : Live x u v) (f w : Bool) :
    frame (replace x f w) 45 11=v ∧ frame (replace x f w) (660+45) 11=w ∧
      Live (frame (replace x f w) (660+660)) v w := by
  have e := h.write f w
  rw [frame_add,frame_add]
  exact ⟨e.pin,e.advance.pin,e.advance.advance⟩

end Rule30.DrumEast.Lamp

