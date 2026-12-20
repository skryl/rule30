import Rule30.TrackSpoolSpindleThread

/-! Compact checks for the common west boundary of a terminal Hold. -/
namespace Rule30.TrackSpool.Spindle.Thread
open Ruler (frame)
open Packet (Has)
open Plan.Packed (join)
open Rule30.Forward (packet Op)
set_option maxRecDepth 26000
set_option maxHeartbeats 13000000
set_option Elab.async false

def hold : Op := 2
def flip : Op := 1

theorem final : ∀b : Bool,valid 0 460 (join 1 456 (packet hold) (Forward.state b)) 104=true := by
  decide +kernel

theorem prior : ∀c : Op,valid 0 912 (join 1 456 (packet hold) (packet c)) 104=true := by
  decide +kernel

theorem idle : valid 0 456 (packet hold) 20=true := by decide +kernel

theorem rest : ∀c d : Op,
    Packet.agree 456 (Packet.evolve (join 1 456 (packet c) (packet d)) 60) (packet c)=true := by
  decide +kernel

variable {x : Row} {j : Int} {c d : Op} {b : Bool}

theorem Slot.last (h : Slot x j hold) (s : Register x (j+456) b) :
    Before x j 0 312 :=
  sound (h.append s) (final b)

theorem Slot.wait (h : Slot x j hold) (s : Slot x (j+456) c) :
    Before x j 0 312 :=
  sound (h.append s) (prior c)

theorem Slot.early (h : Slot x j hold) : Before x j 0 60 :=
  sound h idle

theorem Slot.fresh (h : Slot x j c) (s : Has x (j+456) 120 (packet d)) :
    Slot (frame x 60) j c := by
  have a := (h.append s).after (m:=456) 60 (by decide)
  intro r l
  rw [frame,show j+↑r+↑(60:Nat)=j+↑(60:Nat)+↑r by omega]
  exact a.replace (Nat.le_refl _) (rest c d) r l

end Rule30.TrackSpool.Spindle.Thread
