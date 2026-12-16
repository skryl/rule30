import Rule30.TrackTogglePlan

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

variable {u : Word} (h : u≠[]) {a k : Nat}

include h in
theorem step (p : Stored u a (k+1)) (q : Ready u a k) : Ready u a (k+1) := by
  obtain ⟨x,y⟩ := p
  have z := q.2
  have g : 2*(k+1)=2*k+2 := by omega
  rw [g] at y
  unfold Ready Stored
  rw [later,g]
  rcases show stop u (a+1)≤2*k ∨ stop u (a+1)=2*k+1 ∨
      stop u (a+1)=2*k+2 ∨ 2*k+2<stop u (a+1) by omega with t|t|t|t
  · simp [g,update,unlit,x,y,z,output,lo,visits,t,show stop u (a+1)≤2*k+2 by omega,
      show stop u (a+1)≠2*k+1 by omega,show stop u (a+1)≠2*k+2 by omega]
  · have v := stopAt h a;rw [t] at v
    simp [g,update,unlit,x,y,z,output,lo,visits,t,reply,v]
  · have v := stopAt h a;rw [t] at v
    have l := prior h (by omega : 2*k+1<stop u (a+1))
    simp [g,update,unlit,x,y,z,output,lo,visits,t,reply,v,l]
  have v := prior h t
  have l := prior h (by omega : 2*k+1<stop u (a+1))
  simp [g,update,unlit,x,y,z,output,lo,visits,v,l,show ¬stop u (a+1)≤2*k by omega,
    show ¬stop u (a+1)≤2*k+2 by omega,show stop u (a+1)≠2*k+1 by omega,
    show stop u (a+1)≠2*k+2 by omega]

include h in
theorem all (a k : Nat) : Ready u a k := by
  have aux (m : Nat) (f : ∀j,Stored u m j) (i : Nat) : Ready u m i := by
    induction i with
    | zero => exact start h (f 0)
    | succ i ih => exact step h (f _) ih
  induction a generalizing k with
  | zero => exact aux 0 (fresh u) k
  | succ a ih => exact aux (a+1) (fun i => (ih i).1) k

end Rule30.TrackToggle
