import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardInstall
import Rule30.LampStopBorrowToggleContactArithmetic
import Rule30.LampStopBorrowToggleContactPeriod
import Rule30.Locality

/-!
The delayed pulse survives the stationary test. On the positive
branch we can still name its entire residual duration and payload
in an ordinary Pending port. A stationary edit has the same result
even when it changes the outcome of the controller's later tests.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Ruler (frame)
open LampStop.Borrow.Toggle
open Zero (Pending)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Residual
variable {x : Row} {n T s r : Nat} {j : Int} {v : Bool}

private theorem located (h : Pending x j n true) (k : Int) :
    Pending (view x (j-k)) k n true := by
  constructor
  · intro t e i l
    rw [focus,view,show j-k+(k-24+↑i)=j-24+↑i by omega]
    exact h.1 t e i l
  intro i l
  rw [focus,view,show j-k+(k+↑i)=j+↑i by omega]
  exact h.2 i l

theorem waiting (h : Pending x j (T+wait n v) true) (a : 12∣T)
    (y : Row) (d : 12∣s) (l : 144+s≤wait n v) :
    Pending (Rule30.run (entry x y j T) (date T+s)) (200+↑s) (wait n v-(144+s)) true := by
  let u := edge j T
  let z := Port.mount (line x j (length T)) (receiver u y) u (nominal T)
  have g : Pending z u (nominal T+wait n v) true :=
    (continued h a).east (fun i f => if_neg (by change u-24≤i at f;omega))
  rw [show nominal T+wait n v=date T+s+(wait n v-(144+s)) by unfold date;omega] at g
  have w := g.wait (by unfold date nominal;omega)
  have q : Rule30.run (entry x y j T) (date T+s)=
      view (frame z (date T+s)) (u-(200+↑s)) := by
    change Rule30.run (view z (u-193-7+↑(date T))) _=_
    funext i
    have f := congrFun (focus z (u-193-7+↑(date T)) (date T+s)) (i-↑(date T+s:Nat))
    rw [frame,Int.sub_add_cancel,view,show u-193-7+↑(date T)+(i-↑(date T+s:Nat))=
      u-(200+↑s)+i by omega] at f
    exact f
  rw [q]
  exact located w _

theorem intact {z : Row} (g : Pending (Rule30.run z s) (200+↑s) n true)
    (l : r≤s) (p : Int) (u : p<176+↑r) (b : Bool) :
    Pending (Rule30.run (HiddenTile.Relay.put (Rule30.run z r) p b) (s-r))
      (200+↑s) n true := by
  apply g.east
  intro i e
  rw [show Rule30.run z s=Rule30.run (Rule30.run z r) (s-r) by
    rw [←run_add,Nat.add_sub_of_le l]]
  apply light_cone
  intro k f _
  rw [HiddenTile.Relay.put,if_neg (by omega)]

theorem changed (h : Pending x j (T+wait n v) true) (a : 12∣T)
    (y : Row) (d : 12∣s) (l : 144+s≤wait n v) (u : r≤s) (p : Int) (e : p<176+↑r) (b : Bool) :
    Pending (Rule30.run (HiddenTile.Relay.put (Rule30.run (entry x y j T) (date T+r)) p b)
      (s-r)) (200+↑s) (wait n v-(144+s)) true := by
  have q := waiting h a y d l
  rw [run_add] at q
  rw [run_add (entry x y j T)]
  exact intact q u p e b

end Residual
end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
