import Rule30.TrackToggleJoint

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

def port (u : Word) (t : Nat) := (evolution (input u) t (edge u)).aux.left

def Channel (u : Word) (p : TrackStack.Bits) :=
  ∀t b,port u t=.send b ↔ ∃a,0<a ∧ t=2*a+1 ∧ p a=b

variable {u : Word} (h : u≠[]) {p : TrackStack.Bits} {a t : Nat}

include h in
theorem agrees (g : TrackStack.Channel u p) (x : 0<a) :
    visits u (stop u a) (a-1)=p a := by
  obtain ⟨m,w⟩ := odd a x
  rw [stop,w,rank (location ..),visit,TrackStack.fold h g]

include h in
theorem packet (g : TrackStack.Channel u p) (x : 0<a) :
    port u (2*a+1)=.send (p a) := by
  cases a with
  | zero => omega
  | succ a =>
    have w : stop u (a+1)≤2*(a+1) := by
      have y := TrackStripe.cutoff u _ x
      unfold stop delay at *;omega
    have v := (all h a (a+1)).2
    rw [cross,show origin u (a+1)-↑(a+1:Nat)=edge u by unfold origin;omega,
      show a+1+(a+1)=2*(a+1) by omega,output,if_pos w,reply] at v
    rw [port,delayed]
    exact v.trans (congrArg Flight.send (agrees h g x))

theorem present (n : port u t≠.void) : ∃a,0<a ∧ t=2*a+1 := by
  cases t with
  | zero => exact False.elim (n rfl)
  | succ t =>
    rw [port,delayed] at n
    obtain ⟨a,v,_,y⟩ := traffic u t _ n
    exact ⟨a,v,by omega⟩

include h in
theorem link : Channel u p ↔ TrackStack.Channel u p := by
  constructor
  · intro f
    obtain ⟨q,g⟩ := TrackStack.existsChannel h
    intro a w
    have v := (f _ _).mpr ⟨_,w,rfl,rfl⟩
    have e := Flight.send.inj (v.symm.trans (packet h g w))
    rw [e];exact g _ w
  intro g t b
  constructor
  · intro l
    obtain ⟨a,w,rfl⟩ := present (by rw [l];simp)
    exact ⟨_,w,rfl,Flight.send.inj ((packet h g w).symm.trans l)⟩
  rintro ⟨a,w,rfl,rfl⟩;exact packet h g w

end Rule30.TrackToggle
