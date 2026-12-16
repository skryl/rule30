import Rule30.TrackStripePacket

namespace Rule30.TrackStripe
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)

def start (u : Word) (a j : Nat) := origin u a-↑(depth u (j+1))
def flight (u : Word) (j : Nat) := delay (depth u (j+1))

variable {u : Word} {j a : Nat} {b : Bool}

theorem corridor (w : 0<a) (r : level a=if b then j+3 else j+1) :
    Corridor (run (input u) a) (start u a j) (origin u a) b := by
  have y : Rightmost (Ruler.frame (input u) a) (input u)
      (edge u-↑(depth u (level a))) := by
    cases b
    · rw [show level a=j+1 from r];exact mark u w r
    rw [show level a=j+3 from r];exact mark (j:=j+2) u w r
  have d : depth u (j+1)≤depth u (level a) := by
    rw [r];split
    · exact Nat.le_of_lt (growing u (by omega))
    exact Nat.le_refl _
  have f := far u j
  have m := blank u (edge u-↑(depth u (j+1))) (.inl (by omega))
  refine ⟨?_,?_,?_⟩
  · rw [show start u a j=edge u-↑(depth u (j+1))+↑a by unfold start origin;omega]
    change Ruler.frame (input u) a (edge u-↑(depth u (j+1)))= !b
    cases b
    · rw [show level a=j+1 from r] at y
      cases e : Ruler.frame (input u) a (edge u-↑(depth u (j+1)))
      · exact False.elim (y.1 (e.trans m.symm))
      rfl
    rw [show level a=j+3 from r] at y
    have := growing u (show j+1<j+3 by omega)
    rw [y.2 _ (by omega),m];rfl
  · change Ruler.frame (input u) a (edge u)=true
    rw [y.2 _ (by omega),beginAt]
  intro i h v
  unfold start origin at h;unfold origin at v
  rw [←Int.sub_add_cancel i (↑a)]
  change Ruler.frame (input u) a (i-↑a)=false
  rw [y.2 _ (by omega),blank u _ (.inl (by omega))]

structure Trial (u : Word) (a j : Nat) (b : Bool) : Prop where
  path : Corridor (run (input u) a) (start u a j) (origin u a) b
  contact : Impact (run (input u) a) (start u a j) (origin u a) (flight u j) b
  literal : raw u a (depth u (j+1))=b

theorem trial (w : 0<a) (r : level a=if b then j+3 else j+1) : Trial u a j b := by
  have v := corridor (u:=u) w r
  have f := far u j
  have p : 0<flight u j := by unfold flight delay;omega
  have h := hit p (by unfold start flight delay;omega) v
  refine ⟨v,h,?_⟩
  rw [raw,run_add];exact h.result

end Rule30.TrackStripe
