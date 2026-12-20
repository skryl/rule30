import Rule30.TrackSpoolQuotientFieldChainTrack

/-!
One clock schedule for all inputs of the same width. At step d the
two data rays are site(n,d) and site(n,d+1). The next step reuses
the high output as its low input. Increasing delays put all intervals
in forward time, including at the seam between successive blocks.
-/
namespace Rule30.TrackSpool.Quotient.Field.Chain
open Window
open Ruler (frame)

def periodAt (n d : Nat) := Pulse.delay 305 (span n+d+3)
def stamp (n d : Nat) := base n d+periodAt n d
def enter (s : Schedule) (n d : Nat) := stamp n d+start s (index d)
def leave (s : Schedule) (n d : Nat) := stamp n d+stop s (index d)
def activeTime (s : Schedule) (n d : Nat) := leave s n d-enter s n d
def transfer (s : Schedule) (n d : Nat) := enter s n (d+1)-leave s n d

theorem nextRay (n d : Nat) : site n (d+1)=site n d-1 := by unfold site;omega

theorem twice (n d : Nat) : periodAt n (d+1)=periodAt n d+periodAt n d := by
  rw [periodAt,periodAt,Pulse.delay,Pulse.delay,
    show 305+(span n+(d+1)+3)=305+(span n+d+3)+1 by omega,Nat.pow_succ,Nat.mul_two]

theorem large (n d : Nat) : 1780<periodAt n d := by
  have e := Nat.pow_le_pow_right (show 0<2 by decide) (show 11≤305+(span n+d+3) by omega)
  rw [periodAt,Pulse.delay]
  omega

theorem layout (s : Schedule) (n d : Nat) :
    enter s n (d+1)=stamp n d+periodAt n d+nextStart s (index d) := by
  rw [enter,stamp,twice,stamp,base,base,nextStart]
  by_cases e : index d=0
  · have k : index (d+1)=2387 := by unfold index at *;omega
    rw [if_pos e,k]
    unfold index at e
    omega
  have k : index (d+1)=index d-1 := by unfold index at *;omega
  rw [if_neg e,k]
  unfold index at e
  omega

theorem ordered (s : Schedule) (n d : Nat) :
    base n d<enter s n d ∧ enter s n d≤leave s n d ∧ leave s n d<enter s n (d+1) := by
  rw [layout,leave,enter]
  have t := large n d
  unfold stamp start stop
  omega

theorem interval_length (s : Schedule) (n d : Nat) :
    activeTime s n d=stop s (index d)-start s (index d) := by
  rw [activeTime,leave,enter,Nat.add_sub_add_left]

theorem pinned {x : Row} {n d : Nat} (h : Pulse.Blank x 305) (t : Nat) (r : Int)
    (e : site n d-2≤r) : frame x (t+periodAt n d) r=frame x t r :=
  Pulse.periodic (L:=305) h t (span n+d+3) r (by unfold site at e;omega)

theorem silent {x : Row} (h : Pulse.Blank x 305) (t : Nat) : Pulse.Blank (frame x t) 305 :=
  fun _ l => Pulse.front h _ _ l

theorem agree {x : Row} {n d : Nat} (h : Pulse.Blank x 305) (t : Nat) (r : Int)
    (e : site n d-2≤r) : frame x (stamp n d+t) r=frame (frame x (base n d)) t r := by
  rw [stamp,show base n d+periodAt n d+t=base n d+t+periodAt n d by omega,
    pinned h _ _ e,Ruler.add]

end Rule30.TrackSpool.Quotient.Field.Chain
