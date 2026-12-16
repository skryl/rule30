import Rule30.TrackStampCollision

/-! Only the first newly generated command needs the even-retry
qualification to recover the original word. The qualification is
sharp even for the eight-rule table and opposite stopping outcomes. -/
namespace Rule30.TrackStamp
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500


theorem Visit.after {p : CTS.Program} {x u : Word} {k : Nat} {b : Bool}
    (v : Visit p x k b u) (h : x.length<k) (m : Nat) :
    unpack (probe p x k m)=x := by
  have t := v.stamp m
  cases k with
  | zero => omega
  | succ k =>
    rw [succ,Nat.mul_comm 8 (unit k),Nat.mul_assoc] at t
    exact recover _ _ _ _ (by omega) (.inr (by omega)) t

open TrackSync (payload table)

def trials := 17345258022840258492654817850631894254033801867514382725656920171198503189801786189
def first := Weave.input [false]
def second := Weave.input payload

theorem firstVisit : Visit table first 8 false (Unison.tapeAt table first 8).tail :=
  ⟨by decide,rfl⟩

theorem secondVisit : Visit table second 40 false (Unison.tapeAt table second 40).tail :=
  ⟨by decide,rfl⟩

theorem equalDate :
    trials%2=1 ∧ probe table first 8 trials=probe table second 40 0 := by
  decide +kernel

theorem opposite :
    Weave.Stops (machine payload).compile (false,[false]) ∧
    ¬Weave.Stops (machine payload).compile (false,payload) :=
  ⟨Track.zero payload 1,TrackSignal.immortal (s:=0) ⟨rfl,rfl⟩⟩

theorem crossed :
    unpack (probe table first 8 trials)=second ∧ first≠second := by
  rw [equalDate.2]
  exact ⟨secondVisit.twice 0,by decide⟩

end Rule30.TrackStamp
