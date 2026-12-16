import Rule30.TrackLandingHalt

namespace Rule30.TrackLanding
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open Latch (table)
open TrackTriplet (init first moment arm samples stream rest arrival pulses)
open TrackChime (adjust)
open TrackOrigin (board literal)
open TrackUniform (row tick bit pin stepSize turn gate retry base)
open TrackChime.Beat (Routed)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

theorem east (h : Latch.Emitter P w H) (i : Nat) (s : Slot)
    {a : Int} (l : pin P w i≤a) :
    run (row P w) (date P w i s) (a+↑(delay P w i s)) =
    run (row P w) (tick P w i) a := by
  let t := first w+moment P w i+retry i
  let u := 2^(3*i+2)*(35*(24+s.val))
  have f : Ruler.frame (row P w) (date P w i s)=(gate P w).stream (t+u) := by
    rw [date,Ruler.add,TrackUniform.actual h,factor]
    exact (gate P w).offset _ _
  have m := (gate P w).periodic t (3*i+2) (35*(24+s.val)) (a-↑(tick P w i))
    (by have e := (gate P w).decreasing (show 3*i+1<3*i+2 by omega);unfold pin at l;omega)
  change (gate P w).stream (t+u) _ = _ at m
  unfold t at f m
  rw [←f,←TrackUniform.actual h,Ruler.frame,Ruler.frame,Int.sub_add_cancel] at m
  rwa [show a+↑(delay P w i s)=a-↑(tick P w i)+↑(date P w i s) by unfold date;omega]

theorem corridor (h : Latch.Emitter P w H) (i : Nat) (s : Slot) :
    Quiet.Beam (row P w) (date P w i s) (site P w i s) (bit P w i) (3*i+3) := by
  refine ⟨physical h i s,?_⟩
  intro a l r
  unfold site at l r
  have z := east h i s (a:=a-↑(delay P w i s)) (by omega)
  rw [Int.sub_add_cancel] at z
  rw [z]
  exact (TrackUniform.corridor h i).2 (a-↑(delay P w i s)) (by omega) (by omega)

/-- The actual phase of a period-143 Flare background at this event. -/
def flare (P w : Word) (i : Nat) (s : Slot) :=
  (38+site P w i s+39*↑(date P w i s))%143

theorem allPhases (P w : Word) (i : Nat) (x : Int) :
    ∃s : Slot,∀r : Slot,flare P w i r=x%143 ↔ r=s := by
  obtain ⟨s,q⟩ := unique P w i (-25*(x-38-39*↑(TrackUniform.offset P w i)))
  refine ⟨s,fun r=>?_⟩
  rw [←q,flare,site,pin,TrackUniform.tap,date]
  omega

end Rule30.TrackLanding
