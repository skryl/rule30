import Rule30.TrackCableCount

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)

/-- Translate the same finite warm pair so every sweep can reach
the fixed output. The unknown execution time enters no preparation. -/
def source (u : Word) : Row := fun i => run TrackBeacon.pair (epoch u) (i-1)
def tip0 (u : Word) := epoch u+1
def date (u : Word) (a : Nat) := tip0 u+2*a
def east (u : Word) (a m : Nat) := ↑(tip0 u)+↑a-(m:Int)

theorem shift (u : Word) : source u=fun i => encode u (i-(tip0 u: Int)-anchor u) := by
  funext i
  rw [source,encode,Queue.Fast.Clock.row,show TrackBeacon.clock.P=1 by rfl,Nat.one_mul,
    Ruler.frame,Int.sub_add_cancel]
  unfold tip0
  congr 1;omega

theorem sample (u : Word) (a d : Nat) :
    bit (place u) a d=run (source u) (a+d/2) (east u a (d/2)-↑(d%2)) := by
  rw [TrackMesh.raw,shift]
  have y : (fun i : Int => encode u (i-(tip0 u:Int)-anchor u)) =
      (fun i => encode u (i+(-(tip0 u:Int)-anchor u))) := by
    funext i;congr 1;omega
  rw [y,shifted]
  unfold TrackMesh.stamp east
  dsimp only [place]
  rw [show (2*a+d)/2=a+d/2 by omega]
  congr 1;omega

/-- Each first interruption occurs at or east of site zero.
A unit westward continuation arrives at date a, independently
of how long the pair traveled before the interruption. -/
theorem distance (u : Word) (a : Nat) :
    let m := TrackRay.length u a/2
    1≤east u a m ∧ a+m+(east u a m).toNat=date u a := by
  have := TrackRay.finish u a
  dsimp only
  unfold east date tip0
  omega

theorem speed (u : Word) (a m : Nat) :
    east u a (m+1)=east u a m-1 ∧ east u (a+1) m=east u a m+1 := by
  unfold east;omega

end Rule30.TrackCable
