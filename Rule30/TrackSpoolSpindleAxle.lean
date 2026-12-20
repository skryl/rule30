import Rule30.TrackSpoolSpindleWatchFourRailFifoCompactTapPresent
import Rule30.RulerCarry
import Rule30.Pulse

/-!
A uniform adapter from the recovered high command to a free Ruler
pulse. All ten unspecified bits of the eastern cone may vary. The
first command produces state 0 or 1. Two standard trit instructions
then select the Ruler pulse with the original bit polarity.
-/
namespace Rule30.TrackSpool.Spindle.Axle
open HiddenTile (Strip)
open StripPlan (Part)
open Ruler (frame)
open Quotient.Delay.Select (advance steps)
set_option maxHeartbeats 7000000
set_option maxRecDepth 7400

def adapter : Part := ⟨30,16,0xe3c2047,by decide,by decide⟩
def key (b : Bool) : Weighted.Q := if b then 1 else 0
def tune : List Weighted.Op := [2,1]

theorem table : ∀b : Bool,∀u : Fin 1024,
    advance (2^30*(256*u.val+letter (!b))+adapter.code) 16%65536=
       Packet.trit.state (key b) := by
  decide +kernel

variable {x : Row} {j : Int} {b : Bool}

theorem issue (h : X x j (!b)) (s : Strip x (j-30) 30 adapter.code) :
    Strip (frame x 16) (j-30) 16 (Packet.trit.state (key b)) := by
  obtain ⟨u,v⟩ := Burst.room h (by cases b <;> decide) 10
  have t := HiddenTile.Pace.join s v adapter.bound
  exact (steps t 16).trim (Nat.le_refl _) (table b u)

theorem adjust (h : Weighted.Ready x j (key b) tune) :
    Weighted.Ready (frame x 432) (j-652) (Ruler.pulse b) [] := by
  have e := h.next.next
  have t (q : Weighted.Q) : 12*Weighted.units 2 q=216 ∧ 12*Weighted.units 1 q=216 :=
    by decide +revert
  have z : Weighted.act 1 (Weighted.act 2 (key b))=Ruler.pulse b := by cases b <;> rfl
  rw [(t _).1,(t _).2,z,←run_add,
    show Weighted.width 2=326 by rfl,show Weighted.width 1=326 by rfl,
    show j+↑(216:Nat)-↑(326:Nat)+↑(216:Nat)-↑(326:Nat)=j-652+↑(432:Nat) by omega] at e
  constructor
  · have u := e.tape.shift (-↑(432:Nat)) (y:=frame x 432) (by
      intro i _
      rw [frame,show i+ -↑(432:Nat)+↑(432:Nat)=i by omega])
    rwa [show j-652+↑(432:Nat)+ -↑(432:Nat)=j-652 by omega] at u
  intro i l
  rw [frame,show j-652+↑i+↑(432:Nat)=j-652+↑(432:Nat)+↑i by omega]
  exact e.reg i l

end Rule30.TrackSpool.Spindle.Axle
