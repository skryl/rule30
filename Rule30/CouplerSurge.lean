import Rule30.CouplerGateStream
import Rule30.CopperFront

/-! The increasing westbound 011 train produced by a clear
gap in an ordinary Rule 30 row. A collision on either parity
prevents the same single-column contact. -/
namespace Rule30.Coupler.Surge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open Rotor.Front.Pair.Compass
open Queue (Panel panel launch)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)
open Return (prog atStep)
open Beacon (Fires tap)
open HeadContact (Clear)
set_option maxHeartbeats 320000
set_option maxRecDepth 6200
set_option Elab.async false

def Hit (x : Row) (s : Int) (t : Nat) :=
  (∀i,i<t → run x i s=false) ∧ run x t s=true ∧ run x (t+1) s=true

theorem front {x : Row} {s : Int} {k : Nat} (p : x s=true) (q : Clear x s k)
    (t : Nat) (l : 2*t+1<k) : Hit x (s-↑t) t := by
  have h : run x t (s-↑t)=true := by
    by_cases e : t=0
    · simpa [e,run]
    have y := ((q.short (by omega : 2*t≤k)).read p (by omega))
    rw [(HeadContact.pair x s t).1,q _ (by omega) (by omega)] at y
    simpa using y
  have z := ((q.short (by omega : 2*t+1≤k)).read p (by omega))
  rw [(HeadContact.pair x s t).2,q _ (by omega) (by omega)] at z
  refine ⟨?_,h,?_⟩
  · intro i a
    have e := light_cone (x:=x) (y:=fun _ => false) (t:=i) (i:=s-↑t)
      (fun m lo hi => q m (by omega) (by omega))
    rw [e]
    have b (n : Nat) (u : Int) : run (fun _ => false) n u=false := by
      induction n generalizing u with
      | zero => rfl
      | succ n ih => rw [run,Rule30.step,ih,ih,ih];rfl
    exact b i _
  rw [run,Rule30.step,h,z];rfl

variable (q : Panel) {x : Row} {j : Nat}

theorem length (j d : Nat) : q.distance j+d≤q.distance (j+d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have p := (q.geometry (j+d)).2.1
    have r := (q.geometry (j+(d+1))).2.1
    have g := q.decreasing (show j+d<j+(d+1) by omega)
    omega

theorem passes {l : Nat} (h : q.clear l x=true) (e : j+2≤l) :
    Hit x (Copper.site q j) (q.distance j/2) := by
  obtain ⟨p,g⟩ := Copper.corridor q x l h
  have y := length q j (l-j)
  rw [Nat.add_sub_of_le (by omega : j≤l)] at y
  exact front p g _ (by omega)

theorem stopped (h : q.clear j x=true) (e : x (q.tap j)=true) :
    ¬Hit x (Copper.site q j) (q.distance j/2) := by
  intro v
  have t := Copper.passage q x j h
  rw [e,Copper.lag] at t
  rcases (show (q.distance j+1)/2=q.distance j/2 ∨
      (q.distance j+1)/2=q.distance j/2+1 by omega) with a|a
  · rw [a,v.2.1] at t;contradiction
  rw [a,v.2.2] at t;contradiction

end Rule30.Coupler.Surge
