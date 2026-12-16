import Rule30.TrackChorusListen

namespace Rule30.TrackChorus
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open HiddenTile.Ivy.Fifo (line config)
open ForwardLoom.Spur (heads)
open TrackClock (gap accepts hit strobes reports)
open TrackStack (Cycle Aligned UnitState Boot tape)

def Mark (z : Nat → Bool) (k : Nat) :=
  ∃s t,Heard z k s ∧ Heard z (k+1) t ∧ accepts (t-s)

def Hit (z : Nat → Bool) (k : Nat) :=
  Mark z k ∧ Mark z (k+10) ∧ Mark z (k+20)

def Alarm (z : Nat → Bool) := ∃k,Hit z k

variable {P : CTS.Program} {u : Word} {k : Nat} (h : u≠[])

include h in
theorem marks (P : CTS.Program) (k : Nat) :
    Mark (atZero P u) k ↔ Prior P u (k+1) ∧ accepts (gap (strobes P u) k) := by
  constructor
  · rintro ⟨s,t,f,g,v⟩
    obtain ⟨_,rfl⟩ := (indexedPulse h).mp f
    obtain ⟨y,rfl⟩ := (indexedPulse h).mp g
    exact ⟨y,(same (y k (by omega))).mp v⟩
  rintro ⟨y,v⟩
  exact ⟨_,_,(indexedPulse h).mpr ⟨fun i l => y i (by omega),rfl⟩,
    (indexedPulse h).mpr ⟨y,rfl⟩,(same (y k (by omega))).mpr v⟩

include h in
theorem matchClock (P : CTS.Program) (k : Nat) :
    Hit (atZero P u) k ↔ Prior P u (k+21) ∧ hit (strobes P u) k := by
  rw [Hit,marks h,marks h,marks h]
  constructor
  · rintro ⟨⟨_,x⟩,⟨_,y⟩,z,w⟩;exact ⟨z,x,y,w⟩
  rintro ⟨l,x,y,w⟩
  exact ⟨⟨fun i r => l i (by omega),x⟩,⟨fun i r => l i (by omega),y⟩,l,w⟩

open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track

variable {Q v : Word}

theorem stopping (g : 0<Q.length) (a : Approaches Q v) (h : Weave.input v≠[]) :
    Alarm (atZero (Shape.table Q) (Weave.input v)) ↔
      Weave.Stops (machine Q).compile (false,v) := by
  constructor
  · rintro ⟨k,b⟩;exact TrackClock.sound g ⟨k,((matchClock h _ _).mp b).2⟩
  intro y
  obtain ⟨k,m,e⟩ := TrackClock.early g a y
  refine ⟨k,(matchClock h _ _).mpr ⟨?_,m⟩⟩
  intro i w z
  have := (e i).mp z;omega

end Rule30.TrackChorus
