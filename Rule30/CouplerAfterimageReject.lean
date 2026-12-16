import Rule30.CouplerAfterimageIdle

/-! No successful replayed pair can coincide with any genuinely
selected pair on the nonhalting load. The separation already
holds at the first physical edge test before counting repeats. -/
namespace Rule30.Coupler.Afterimage
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
open Current (clock line pin time stamp span epoch station hops Hear Report range)
open Ruler (frame)
open Queue.Flare.Mill (slide slideRun)
open Current (boot offset setup encode origin)
open Chorus (Wake wakeSite)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

open Track.Twin.Fixed (P)
open TrackBeacon.Residue (compare Stops)
open Surge (selected index)

def Legitimate (u : Word) (z s : Int) :=
  ∃i n,selected u i ∧ z=wakeSite P u (index i) n ∧ s=station P u (index i) n

theorem excluded {x y j K : Nat} {z s : Int} (h : ¬Stops ⟨0,x,y⟩)
    (g : Evidence (tape x y) z s j K) : ¬Legitimate (tape x y) z s := by
  rintro ⟨i,n,k,hz,hs⟩
  rw [hz,hs] at g
  exact Chorus.rejects (Chorus.no compare ⟨0,x,y⟩ h i n k) g.1

theorem separation (N : Nat) :
    ∃x, N<x ∧ ¬Stops ⟨0,x,x⟩ ∧
      ∀K,∃j z s, Evidence (tape x x) z s j K ∧ ¬Legitimate (tape x x) z s := by
  obtain ⟨x,y,d,p,_,_,_,r,_,i,_,e⟩ := counterfeit (by decide : 0<1) N
  refine ⟨x,p,r,fun K => ?_⟩
  obtain ⟨n,_,_,v⟩ := e K 0
  exact ⟨_,_,_,v,excluded r v⟩

theorem initial {Q w : Word} {j n : Nat} (h : 67≤j) :
    edge Q w≤station Q w j n := by
  have l := Chorus.ready Q w j n h
  have e := firstAt Q w j n
  unfold edge wakeSite at *
  omega

end Rule30.Coupler.Afterimage
