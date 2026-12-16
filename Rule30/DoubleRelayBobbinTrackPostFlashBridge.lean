import Rule30.DoubleRelayBobbinTrackPostFlashPass
import Rule30.PentaBridgeAlarm

/-! A common receiver on two cyclic-tag inputs. Both interventions
reverse a cofinal stationary four-cell verdict, with no external clock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Penta.Bridge (row)
set_option Elab.async false

private theorem fitted (b : Bool) :
    Pin.Port (run (row b) (2776+4388)) (233840-↑(4388:Nat)) ∧
    Pin.Fits (2776+4388) (233840-↑(4388:Nat)) := by
  rw [Penta.Bridge.installed,show 2776+4388=7163+1 by decide,
    show (233840:Int)-↑(4388:Nat)=Pin.place (7163+1) by decide +kernel]
  exact ⟨Pin.cover ..,Pin.ready _⟩

theorem ordinary (b : Bool) : Service (signal (row b)) (!b) 466065 := by
  have f := port (fitted b).1 (fitted b).2
  rw [Penta.Bridge.endpoint] at f
  exact f

theorem edited (b : Bool) : Service (toggle (row b) 2776 233840) b 466065 := by
  have f := open_path (fitted b).1 (fitted b).2 (Penta.Bridge.route b)
  rw [Penta.Bridge.endpoint,Bool.not_not] at f
  exact f

/-- Both observers may start at arbitrary, independent cuts. -/
theorem causal (b : Bool) (u v : Nat) :
    run (row b) 2776 233840=b ∧
    ((∃t,u≤t ∧ signal (row b) t=true) ↔ Halts CTS.next CTS.halted (Penta.Bridge.initial b)) ∧
    ((∃t,v≤t ∧ toggle (row b) 2776 233840 t=true) ↔
      ¬Halts CTS.next CTS.halted (Penta.Bridge.initial b)) := by
  rw [(ordinary b).read u,(edited b).read v,Penta.Bridge.halts]
  exact ⟨Penta.Bridge.generated b,by cases b <;> decide,by cases b <;> decide⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bridge
