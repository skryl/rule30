import Rule30.TrackToggleBoot

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open TrackStack (Signal Output)
open TrackCable (atSite)

def Stream (u : Word) (i : Int) (p : TrackStack.Bits) :=
  ∀t b,(node u t i).core.aux.left=.send b ↔ ∃a,0<a ∧ t=2*a+1 ∧ p a=b

/-- The receiver reads the actual local port of the extended automaton.
The remainder of the observer is Stack's external event protocol. -/
def Stop (u : Word) (P : CTS.Program) (T : Nat) :=
  ∃i a n p d,(node u 1 i).outlet=true ∧ (node u (2*a+1) i).pulse=true ∧
    TrackStack.Ready a n ∧ Stream u i p ∧ Output (2*a+1) (fun s => p (a+s)) P n d ∧
    T=d+(-i).toNat

variable {u : Word} (h : u≠[]) {P : CTS.Program} {T s k d start : Nat}
  {p : TrackStack.Bits} {q : TrackStack.UnitState P}

include h in
theorem stream : Stream u (edge u) p ↔ TrackStack.Channel u p := by
  simp only [Stream,data,←link h,Channel]

theorem shift (f : Signal start p k s q d) : Signal (start+1) p k s q (d+1) := by
  induction f with
  | @here k s q z =>
    rw [show atSite start k s+k+1=atSite (start+1) k s+k by unfold atSite;omega]
    exact .here z
  | next x _ ih => exact .next x ih

theorem back {base : Nat} (e : start=base+1) (f : Signal start p k s q d) :
    ∃b,Signal base p k s q b ∧ d=b+1 := by
  induction f with
  | @here k s q z => exact ⟨_,.here z,by unfold atSite;omega⟩
  | next x _ ih => obtain ⟨_,v,r⟩ := ih;exact ⟨_,.next x v,r⟩

include h in
theorem delayOne (P : CTS.Program) : Stop u P T ↔ ∃t,TrackStack.Stop u P t ∧ T=t+1 := by
  have r : (-edge u).toNat=body u := by unfold edge;omega
  constructor
  · rintro ⟨i,a,n,c,b,f,pul,z,l,v,w⟩
    have y := (portAt u 0 i).mp f;subst i
    have e := (boot ..).mp pul
    have eq : a=epoch u := by omega
    subst a
    rw [(TrackStack.ready u).mp z,TrackStack.view h ((stream h).mp l)] at v
    obtain ⟨d,x,j⟩ := back rfl v
    exact ⟨d+body u,(TrackStack.exact h P).mpr ⟨d,x,rfl⟩,by omega⟩
  rintro ⟨t,l,rfl⟩
  obtain ⟨d,x,rfl⟩ := (TrackStack.exact h P).mp l
  obtain ⟨w,y⟩ := TrackStack.existsChannel h
  refine ⟨edge u,epoch u,u.length,w,d+1,(portAt u 0 _).mpr rfl,(boot ..).mpr rfl,
    (TrackStack.ready _).mpr rfl,(stream h).mpr y,?_,by omega⟩
  rw [TrackStack.view h y]
  exact shift x

end Rule30.TrackToggle
