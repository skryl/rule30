import Rule30.DoubleRelayBobbinTrackRetryRailAlarm
import Rule30.CopperGuardSuffixTrack
/-!
On the geometric Rail, a whole widening neighborhood of the
moving observer resets at every scheduled hold. The western
part of the reset is blank. This hides the jump between adjacent
rays from any sufficiently late local observation.
-/
namespace Rule30.Copper.GuardRail
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
open CTS (Program)
open DoubleRelay.Bobbin.Track.Retry
open Rail (lag block site record)
open GuardSuffix (Sensor Filter Entry Solves path Hit Meets)
set_option maxRecDepth 8192
set_option Elab.async false

variable (p : Program)
local notation "Q" => Queue.panel p

def base := (Q).stream 0
def shift (w : Word) := (Q).P*Queue.launch 0 w

theorem installed (w : Word) : (Queue.code p).row w=frame (base p) (shift p w) := by
  rw [base,shift,(Q).offset,Nat.zero_add,Queue.encoded]
  rfl

theorem blank (u : Nat) (i : Int) (h : i+2*↑u< -2) :
    frame (base p) u i=false := by
  rw [base,(Q).fromSeed,←Ruler.add,Nat.mul_zero,frame]
  exact ((Q).e.start.after _).2 _ (by change _<0-_;omega)

theorem reset (k : Nat) (i : Int) (l : -2*↑k≤i) :
    frame (base p) (block p k) i=base p i := by
  have h := Nat.mul_le_mul_right k (show 2≤Sparse.largest p+2 by omega)
  have z := Queue.Diagonal.horizon p ((Sparse.largest p+2)*k)
  rw [base,Rail.clock,(Q).offset,←Nat.mul_one (2^((Sparse.largest p+2)*k))]
  exact (Q).periodic _ _ _ _ (by omega)

theorem silent (k u : Nat) (i : Int) (l : -2*↑k≤i) (h : i+2*↑u< -2) :
    frame (base p) (block p k+u) i=false := by
  rw [Ruler.add,Ruler.same (reset p k) _ _ l,blank p u _ h]

theorem covered (k t : Nat) (h : block p k≤t) : k≤lag p t := by
  have q := (Rail.bounded p t).2
  by_cases e : k≤lag p t
  · exact e
  by_cases v : lag p t+1=k
  · rw [v] at q;omega
  have := Rail.increasing p (show lag p t+1<k by omega)
  omega

theorem step (t a : Nat) (h : a≤lag p t) :
    lag p (a+t)=lag p t ∨
      lag p (a+t)=lag p t+1 ∧ ∃u<a,a+t=block p (lag p t+1)+u := by
  have b := (Rail.bounded p t).2
  by_cases g : block p (lag p t+1)≤a+t
  · have q := Rail.positive p (lag p t+1)
    have z := Rail.grows p (lag p t+1)
    obtain ⟨u,r⟩ := Nat.exists_eq_add_of_le g
    exact .inr ⟨Rail.at_block p g (by omega),u,by omega,r⟩
  by_cases d : a=0
  · exact .inl (by rw [d,Nat.zero_add])
  have j : block p (lag p t)≤t := (Rail.bounded p t).1.resolve_left (by omega)
  exact .inl (Rail.at_block p (by omega) (by omega))

end Rule30.Copper.GuardRail
