import Rule30.TrackNativeWidth

namespace Rule30.TrackNative
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackSeed

variable {u : Word} {j a : Nat} {b : Bool}

structure Corridor (x : Row) (p q : Int) (b : Bool) : Prop where
  west : x p= !b
  east : x q=true
  gap : ∀i,p<i → i<q → x i=false

/-- The translated western boundary of the input patch supplies the
same high carrier on both readings of every generated symbol. -/
theorem corridor (l : Wide u j) (w : 0<a)
    (r : level a=if b then j+3 else j+1) :
    Corridor (run (input u) a) (start u a j) (boundary u a) b := by
  have x := ruler u a w
  have d : depth u (j+1)≤depth u (level a) := by
    rw [r];split
    · exact Nat.le_of_lt (growing u (by omega))
    exact Nat.le_refl _
  have z : (pad u:Int)-↑(depth u (j+1))< -(pad u:Int) := by
    unfold Wide at l;omega
  have m := blank u _ (.inl z)
  refine ⟨?_,?_,?_⟩
  · change Ruler.frame (input u) a ((pad u:Int)-↑(depth u (j+1)))= !b
    cases b
    · rw [show level a=j+1 from r] at x
      cases e : Ruler.frame (input u) a ((pad u:Int)-↑(depth u (j+1)))
      · exact False.elim (x.1 (e.trans m.symm))
      rfl
    rw [show level a=j+3 from r] at x
    have := growing u (show j+1<j+3 by omega)
    rw [x.2 _ (by omega),m];rfl
  · rw [show boundary u a= -(pad u:Int)+↑a by unfold boundary;omega]
    change Ruler.frame (input u) a (-(pad u:Int))=true
    rw [x.2 _ (by omega),(bound u).1]
  intro i h v
  unfold start at h;unfold boundary at v
  rw [←Int.sub_add_cancel i (↑a)]
  change Ruler.frame (input u) a (i-↑a)=false
  rw [x.2 _ (by omega),TrackSeed.blank _ _ (.inl (by omega))]

end Rule30.TrackNative
