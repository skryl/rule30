import Rule30.QueueDialClickResult
import Rule30.RulerReturn

/-! An even-time identity for two adjacent initial changes forces an isolated high next to a tap of the desired order. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
open Portal (Test)
local notation "vote" => ForwardLoom.Bobbin.Dispatch.parity
local notation "FT" => QueueVeto.FuseTrack.Trial

open Tower.Sentry.Canal hiding start
open Solo.Gate (port entry)
open Ruler.Logic (delta step_delta)
open Flare.Copy (flip)
open Flare.Focus (aged location)
set_option Elab.async false

theorem changed (x : Row) (i : Int) : Rightmost x (Flare.Copy.flip x i) i := by
  refine ⟨by simp [Flare.Copy.flip],?_⟩
  intro j g;rw [Flare.Copy.flip,if_neg (by omega)]

def near (x : Row) (i : Int) := Flare.Copy.flip x (i+1)
def far (x : Row) (i : Int) := Flare.Copy.flip x (i+2)

theorem next (x : Row) (i : Int) (t : Nat) :
    (delta x (near x i) (i+2) t ^^ delta (far x i) (near (far x i) i) (i+2) t)=decide (t%2=1) := by
  induction t with
  | zero =>
    simp [delta,Ruler.origin,near,far,Flare.Copy.flip,show i≠i+1 by omega,show i≠i+2 by omega]
  | succ t ih =>
    have h (y : Row) : Rightmost y (near y i) (i+2-1) := by
      rw [show i+2-1=i+1 by omega];exact changed ..
    have u : frame x t (i+2)≠frame (far x i) t (i+2) := (Ruler.front (changed x (i+2)) t).1
    have r : decide ((t+1)%2=1)=(!decide (t%2=1)) := by
      by_cases e : t%2=1
      · rw [decide_eq_true e,decide_eq_false (by omega : (t+1)%2≠1)];rfl
      rw [decide_eq_false e,decide_eq_true (by omega : (t+1)%2=1)];rfl
    rw [step_delta (h x),step_delta (h (far x i)),r,←ih]
    exact (show ∀a b c d : Bool,c≠d → ((a ^^ !c) ^^ (b ^^ !d))=(!(a ^^ b)) by decide)
      _ _ _ _ u

theorem square (x : Row) (i : Int) {t : Nat} (e : t%2=0) :
    ((frame x t i ^^ frame (near x i) t i) ^^
      (frame (far x i) t i ^^ frame (near (far x i) i) t i))=false := by
  have d := next x i t
  rw [delta,delta,show i+2-2=i by omega,e] at d
  exact d

theorem stable {x : Row} {j : Int} {t : Nat}
    (h : ∀i≥j,frame x t i=x i) : ∀i≥j,frame (Flare.Copy.flip x j) t i=Flare.Copy.flip x j i := by
  have f := Ruler.front (changed x j) t
  intro i l
  rcases (show j=i ∨ j<i by omega) with g|g
  · subst i
    rw [Bool.eq_not_of_ne (Ne.symm f.1),h _ l,Flare.Copy.flip,if_pos rfl]
  rw [←f.2 _ g,h _ l,←(changed x j).2 _ g]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Spark
