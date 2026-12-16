import Rule30.TrackNativeImpact

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

variable {u : Word} {j a : Nat} {b : Bool} {v : Word}

structure Trial (u : Word) (a j : Nat) (b : Bool) : Prop where
  path : Corridor (run (input u) a) (start u a j) (boundary u a) b
  contact : Impact (run (input u) a) (start u a j) (boundary u a) (flight u j) b
  literal : run (input u) (a+flight u j) (site u a j)=b
  arrival : ↑(a+flight u j:Nat)+site u a j=(2:Int)*a-pad u ∨
    ↑(a+flight u j:Nat)+site u a j=(2:Int)*a-pad u+1

theorem trial (l : Wide u j) (w : 0<a)
    (r : level a=if b then j+3 else j+1) : Trial u a j b := by
  have v := corridor l w r
  obtain ⟨p,_,y⟩ := timing l
  have q := source (a:=a) l
  have h := hit p (by omega) v
  refine ⟨v,h,?_,?_⟩
  · rw [run_add];exact h.result
  unfold site boundary at *
  omega

theorem rank (e : index a=TrackBeacon.clock.tap j) : level a=j := by
  rw [index] at e
  rcases Nat.lt_trichotomy (level a) j with y|y|y
  · have := TrackBeacon.clock.decreasing y;omega
  · exact y
  have := TrackBeacon.clock.decreasing y;omega

theorem dual (l : Wide u j) (e : a=launch j (b::v)) :
    Trial u (a+2^j) j b ∧ Trial u (a+3*2^j) j (!b) := by
  have := Nat.two_pow_pos j
  constructor <;> apply trial l (by omega) <;> apply rank <;> rw [e]
  · cases b
    · exact fall j v
    rw [TrackNeedle.short,indexed];rfl
  cases b
  · rw [long,indexed];rfl
  exact rise j v

end Rule30.TrackNative
