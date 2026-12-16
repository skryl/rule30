import Rule30.PentaTollEyeLatchAutonomy

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 560000
set_option maxRecDepth 9000
set_option Elab.async false
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Rule30.Routing.Op (LeftEq)
open Rule30.Diagonal.Packets.Spatial (cone)
set_option maxRecDepth 5000
variable {x y : Row} {q b : Bool}

open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (Determined determines encode)

theorem determined : Determined (experiment false false) (-1-↑(278148:Nat)) (2*278148) := by
  apply determines (s:=208611) (d:=69537) (by decide) (by decide)
  intro j l
  let i := j+278148
  have h : Ready (run (experiment false false) 139074) decision 0 (result (false,false) 0) :=
    continueWith _ false false
  have a := (h.after (steps (false,false)) (1+1)).base i (by unfold i;omega)
  have b := (h.after (steps (false,false)) 1).base i (by unfold i;omega)
  rw [Nat.zero_add,recurring.same] at a
  rw [Nat.zero_add] at b
  rw [right,right,show j+↑(278148:Nat)=i by unfold i;omega,
    show j+↑(69537:Nat)+↑(208611:Nat)=i by unfold i;omega,
    show 278148=139074+period*(1+1) by decide,
    show 208611=139074+period*1 by decide,run_add,run_add]
  exact a.trans b.symm

def loadPair (w : List Bool) := experiment (w[0]?.getD false) (w[1]?.getD false)
def encoding := Diagonal.Packets.Spatial.encode (experiment false false) 278148 (2*278148) 38 loadPair

theorem encoded (u : List Bool) : encoding.row u=loadPair u := by
  apply determined.encoded (m:=38) (f:=loadPair)
  · intro j l
    exact joint _ _ _ _ _ j (Or.inl l)
  intro j l
  unfold loadPair
  rw [experiment,connect,if_neg (by omega),rest _ _ _ (Or.inr l)]

theorem xor (q b : Bool) :
    ((∃t,double (encoding.row [q,b]) t) ↔ (q ^^ b)=true) ∧
    ((∀m,∃t,m≤t ∧ double (encoding.row [q,b]) t) ↔ (q ^^ b)=true) := by
  rw [encoded]
  exact unedited q b

end Rule30.Penta.Toll.EyeLatch
