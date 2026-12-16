import Rule30.DrumEastLampRide
import Rule30.DrumEastLampFlip
import Rule30.DrumEastLampPort

/-! One complete 220-block slot. The ordinary lamp and its single-site
comparison both pass through the same eastern contact. -/
namespace Rule30.DrumEast.Lamp
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
open Fifo (choose)
open Roll (plain safePlain)

open EdgeTrain (put)

def path := plain 8++transport
def leg := path++(plain 225++(plain 19++plain 81))
def script := approach++153202::leg

def contact (x : Row) (f : Bool) := frame (exit (frame x 51) f) 527
def next (x : Row) (f : Bool) := frame (contact x f) 81
def replace (x : Row) (f v : Bool) := frame (put (contact x f) 517 v) 81

theorem length : script.length=660 := by
  simp only [script,approach,leg,path,List.length_append,List.length_cons]
  rfl

theorem safePath : path.all safe=true := by
  rw [path,List.all_append,safePlain,protectedTransport];rfl

theorem physical (x : Row) : contact x false=frame x 579 := by
  rw [contact,ordinary,← frame_add,← frame_add]

theorem automatic (x : Row) : next x false=frame x 660 := by
  rw [next,physical,← frame_add]

variable {x : Row} {ys : List Nat} {a b f : Bool}

theorem arriving (h : Held x (leg++ys) 680 (sent a b f)) :
    Held (frame x 527) (plain 81++ys) (size b (xor a f)) (port b (xor a f)) := by
  rw [leg,List.append_assoc,List.append_assoc,List.append_assoc] at h
  have e : Held (frame x 508) (plain 19++(plain 81++ys)) 690 (wide b (xor a f)) := by
    cases f with
    | false =>
      have v := (h.pass safePath (actualRide a b)).pass (safePlain 225) (actualArrives a b)
      rw [← frame_add] at v
      exact v
    | true =>
      have v := (h.pass safePath (revisedRide a b)).pass (safePlain 225) (revisedArrives a b)
      rw [← frame_add] at v
      exact v
  have v := e.pass (safePlain 19) (openPort b (xor a f))
  rw [← frame_add] at v
  exact v

theorem activity (h : Held x (script++ys) 690 (wide a b)) (f : Bool) :
    run (frame x 51) 8 11=a ∧
    Held (contact x f) (plain 81++ys) (size b (xor a f)) (port b (xor a f)) := by
  rw [script,List.append_assoc,List.cons_append] at h
  obtain ⟨p,v⟩ := emit (h.pass safeApproach (positioned a b)) f
  exact ⟨p,arriving v⟩

theorem cycle (h : Held x (script++ys) 690 (wide a b)) (f : Bool) :
    contact x f 517=xor a f ∧ Held (next x f) ys 690 (wide b (xor a f)) :=
  release (activity h f).2

theorem overwrite (h : Held x (script++ys) 690 (wide a b)) (f v : Bool) :
    Held (replace x f v) ys 690 (wide b v) :=
  write (activity h f).2 v

end Rule30.DrumEast.Lamp

