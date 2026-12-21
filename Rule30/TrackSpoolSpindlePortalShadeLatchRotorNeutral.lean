import Rule30.TrackSpoolSpindlePortalShadeLatchRotorFeedOpen
import Rule30.BobbinRelayRailTwinQuartetNeutralRun

/-!
A handoff with no increments. After an arbitrary prefix has reached a
quartet marker against a repeated swap supply, the supply can be cut at
a predetermined distance. Both count and label arrive unchanged, even
for a continuation that is not stable under a pulse.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle
open RingScan Carry Shadow.Control Counter Growth
open Quartet (AtLabel Label)
open Quartet.Neutral (blocks cut strip)
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option maxRecDepth 4900

variable {x : Tape} {n i t : Nat} {j : Label}

theorem traceAt (h : drop x n=strip) (l : i≤t) :
    trace x (cut n t) i=Quartet.Closure.history i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Profile.join,trace,trace,Quartet.Neutral.stateAt h (show i≤t by omega),
      ih (by omega),Buffer.successor]

def tape (x : Tape) (n t : Nat) (s : Tape) :=
  Rec.concat x (cut n t) (Quartet.Closure.prepare (t+45*blocks t) s)

theorem start (x : Tape) (n t : Nat) (s : Tape) :
    ∀k<cut n t,steps (tape x n t s) t k=steps x t k :=
  Buffer.agree (fun _ hk => if_pos hk) t

theorem finish (h : drop (steps x t) n=strip) (s : Tape) :
    drop (steps (tape x n t s) t) (cut n t)=Quartet.Closure.prepare (45*blocks t) s := by
  rw [Repeat.before,Buffer.trits (start x n t s) t,traceAt h (Nat.le_refl t),tape,Rec.tail,
    show 45*blocks t=15*(3*blocks t) by omega,Quartet.Closure.full,
    Quartet.Closure.prepare,Quartet.Closure.add,Quartet.Phase.both,Repeat.packed]

theorem edition (h : drop (steps x t) n=strip) (s : Tape) :
    drop (steps (tape x n t s) t) n=
    Rec.concat strip (60*blocks t) (Quartet.Closure.prepare (45*blocks t) s) := by
  funext k
  rw [Rec.concat]
  split
  · exact (start x n t s (n+k) (by unfold Quartet.Neutral.cut;omega)).trans (congrFun h k)
  have e := congrFun (finish h s) (k-60*blocks t)
  rw [drop,show cut n t+(k-60*blocks t)=n+k by unfold Quartet.Neutral.cut;omega] at e
  exact e

theorem connect (h : AtLabel (steps x t) n i j) (d : drop (steps x t) n=strip) (s : Tape) :
    AtLabel (steps (tape x n t s) (t+45*blocks t)) (cut n t) i j ∧
    drop (steps (tape x n t s) (t+45*blocks t)) (cut n t)=s := by
  obtain ⟨v,l,u⟩ := h
  have p := Buffer.keep (x:=steps (tape x n t s) t)
    (fun k hk => start x n t s k (by unfold Quartet.Neutral.cut;omega)) u
  rw [steps_add]
  exact Quartet.Neutral.through ⟨v,l,p⟩ (edition d s)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal.Shade.Latch.Rotor.Decision.Drive.Idle
