import Rule30.TrackToggleLane

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

def lo (u : Word) (a : Nat) : Nat → Bool
  | 0 => false
  | k+1 => visits u (2*k+1) a

def Stored (u : Word) (a k : Nat) :=
  (cross u a k).near=lo u a k ∧ (cross u a k).far=visits u (2*k) a

def reply (u : Word) (a : Nat) := visits u (stop u (a+1)) a

def output (u : Word) (a k : Nat) : Flight :=
  if stop u (a+1)≤2*k then .send (reply u a) else .scan

def Ready (u : Word) (a k : Nat) :=
  Stored u (a+1) k ∧ (cross u (a+1) k).left=output u a k

variable {u : Word} (h : u≠[]) {a k : Nat}

theorem fresh (u : Word) (k : Nat) : Stored u 0 k := by
  have y := blank u (0+k) (origin u 0-↑k) (by unfold origin;omega)
  exact ⟨y.1.trans (by cases k <;> rfl),y.2⟩

theorem headLamp (u : Word) (a : Nat) : (cross u a 0).lamp=true :=
  (light ..).mpr (by unfold origin;omega)

theorem unlit (u : Word) (a k : Nat) : (cross u a (k+1)).lamp=false :=
  darkAt _ _ _ (by unfold origin;omega)

include h in
theorem stopAt (u' : Nat) : raw u (u'+1) (stop u (u'+1))=false :=
  (TrackStripe.scan h _ (by omega : 0<u'+1)).2.1

include h in
theorem prior {d : Nat} (f : d<stop u (a+1)) : raw u (a+1) d=true :=
  (show ∀b : Bool,b≠false → b=true by decide) _ ((TrackStripe.scan h _ (by omega : 0<a+1)).2.2 d (by omega) f)

include h in
theorem start (p : Stored u a 0) : Ready u a 0 := by
  obtain ⟨x,y⟩ := p
  unfold Ready Stored
  rw [first]
  by_cases z : stop u (a+1)=0
  · have v := stopAt h a;rw [z] at v
    simp [update,headLamp,lo,x,y,v,output,reply,visits,z]
  have v := prior h (by omega : 0<stop u (a+1))
  simp [update,headLamp,lo,x,y,v,output,visits,z]

end Rule30.TrackToggle
