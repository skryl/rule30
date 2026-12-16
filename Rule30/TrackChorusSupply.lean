import Rule30.TrackChorusRelay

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

open TrackToggle (node boot portAt stream Stream)

def Pulse (P : CTS.Program) (u : Word) (t d : Nat) :=
  ∃i a n p k s q,(node u 1 i).outlet=true ∧ (node u (2*a+1) i).pulse=true ∧
    TrackStack.Ready a n ∧ Stream u i p ∧ Visit P n (fun r => p (a+r)) k s q ∧
    t=TrackCable.atSite (2*a+1) k s ∧ d=(-i).toNat+k

noncomputable def supply (P : CTS.Program) (u : Word) : Supply :=
  fun t d => by classical exact decide (Pulse P u t d)

noncomputable def atZero (P : CTS.Program) (u : Word) (t : Nat) :=
  relay (supply P u) t 0 0

def A (P : CTS.Program) (u : Word) (k : Nat) := launch (3*k) (line P u k)

def arrival (P : CTS.Program) (u : Word) (k : Nat) :=
  2*A P u k+7*k+6*body u+1

variable {P : CTS.Program} {u : Word} {t d : Nat} (h : u≠[])

include h in
theorem emission (P : CTS.Program) :
    supply P u t d=true ↔ ∃k,Prior P u k ∧ t=2*A P u k+k+1 ∧ d=body u+k := by
  classical
  rw [supply,decide_eq_true_eq]
  have r : (-edge u).toNat=body u := by unfold edge;omega
  constructor
  · rintro ⟨i,a,n,p,k,s,q,f,b,g,l,v,w,z⟩
    have y := (portAt u 0 i).mp f;subst i
    have e := (boot ..).mp b
    have eq : a=epoch u := by omega
    subst a
    rw [(TrackStack.ready u).mp g,TrackStack.view h ((stream h).mp l)] at v
    have m := aligned h v
    have j : epoch u+s=A P u k := m.2.2.2.1
    exact ⟨_,m.1,by unfold TrackCable.atSite at w;omega,by omega⟩
  rintro ⟨k,m,e,z⟩
  obtain ⟨s,q,v⟩ := reached h m
  have j : epoch u+s=A P u k := (aligned h v).2.2.2.1
  obtain ⟨p,g⟩ := TrackStack.existsChannel h
  refine ⟨edge u,epoch u,u.length,p,k,s,q,(portAt u 0 _).mpr rfl,(boot ..).mpr rfl,
    (TrackStack.ready _).mpr rfl,(stream h).mpr g,?_,by unfold TrackCable.atSite;omega,by omega⟩
  rw [TrackStack.view h g];exact v

include h in
theorem hear (P : CTS.Program) :
    atZero P u t=true ↔ ∃k,Prior P u k ∧ t=arrival P u k := by
  rw [atZero,zero]
  constructor
  · rintro ⟨s,m,e,y⟩
    obtain ⟨k,q,z,w⟩ := (emission h P).mp e
    exact ⟨k,q,by unfold arrival;omega⟩
  rintro ⟨k,q,rfl⟩
  exact ⟨_,_,(emission h P).mpr ⟨k,q,rfl,rfl⟩,by unfold arrival;omega⟩

end Rule30.TrackChorus
