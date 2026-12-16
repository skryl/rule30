import Rule30.TrackPostLayout

namespace Rule30.TrackPost
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State input origin
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackNext (site ray decode)
open TrackRay (command)

def Sample (x : Row) (i j : Nat) (b : Bool) :=
  ∃a,Arm x i a ∧ (run x (a+lag j) i == polarity j)=b

theorem unique {x : Row} {i a t : Nat} (v : Arm x i a) (w : Arm x i t) : a=t := by
  obtain ⟨s,f,_,l⟩ := v
  obtain ⟨j,g,_,q⟩ := w
  have y := f.unique g;subst j
  exact l.unique q

variable {P : CTS.Program} {u v : Word} (h : u≠[]) {k : Nat} (w : 0<k) {b : Bool}

include w in
theorem atPost (r : Nat) :
    run (input u) (age P u k+r) (post P u k)=trace u (age P u k) r := by
  rw [position w,trace]

include h w in
theorem accepts (z : command P u k=b::v) (c : Bool) :
    Sample (input u) (post P u k) (3*k) c ↔ c=b := by
  have g := armAt (P:=P) (u:=u) w
  have f : (run (input u) (age P u k+lag (3*k)) (post P u k) == polarity (3*k))=b := by
    rw [atPost w,age,z,read h]
  constructor
  · rintro ⟨s,p,y⟩
    rw [unique p g,f] at y;exact y.symm
  rintro rfl
  exact ⟨_,g,f⟩

include h w in
theorem announce : Diff u (age P u k) (lag (3*k-1)) := by
  apply label h (Queue.range ..).1
  rw [rank (indexed ..)];omega

include h w in
theorem precursor :
    run (input u) (age P u (k+1)+lag (3*k)) (post P u (k+1))=trace u 0 (lag (3*k)) := by
  rw [atPost (by omega)]
  have q := announce (P:=P) h (show 0<k+1 by omega)
  have e := q.2.2 _ (Nat.zero_le _) (increasing (show 3*k<3*(k+1)-1 by omega))
  exact Classical.byContradiction e

end Rule30.TrackPost
