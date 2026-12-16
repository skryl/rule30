import Rule30.TrackPrismRail

namespace Rule30.TrackPrism
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)

def take (x : Row) (z : Int) (d : Nat) :=
  (run x ((d+1)/2) (z-↑((d+1)/2:Nat)),run x (d/2) (z-1-↑(d/2:Nat)))

/-- Compare the unedited launch and two single changes. For even depth,
read two adjacent sites. For odd depth, read a single site twice. -/
def Full (x : Row) (z : Int) (d : Nat) :=
  let p := take x z d
  let q := take (flip x z) z d
  let r := take (flip x (z-1)) z d
  p≠q ∧ p≠r ∧ q≠r

theorem capacity (x : Row) (z : Int) (d : Nat) :
    Full x z d ↔ ∀m,m<d → clear x z m=false := by
  rw [←two,←edgeDiff,←edgeDiff]
  unfold Full take
  dsimp only
  rw [west x z (d/2) (z-1-↑(d/2:Nat)) (by omega)]
  exact (show ∀a b c e f : Bool,((a,b)≠(c,b) ∧ (a,b)≠(e,f) ∧ (c,b)≠(e,f)) ↔
    c≠a ∧ f≠b by decide) _ _ _ _ _

theorem sealed {x : Row} {z : Int} {d t : Nat} (h : d≤t) (g : ¬Full x z d) :
    ¬Full x z t :=
  fun l => g ((capacity x z d).mpr (fun m v => (capacity x z t).mp l m (by omega)))

theorem even (x : Row) (z : Int) (n : Nat) :
    take x z (2*n)=(run x n (z-↑n),run x n (z-↑n-1)) := by
  rw [take,show (2*n+1)/2=n by omega,show 2*n/2=n by omega];congr 2;omega

theorem odd (x : Row) (z : Int) (n : Nat) :
    take x z (2*n+1)=(run x (n+1) (z-1-↑n),run x n (z-1-↑n)) := by
  rw [take,show (2*n+1+1)/2=n+1 by omega,show (2*n+1)/2=n by omega];congr 2;omega

end Rule30.TrackPrism
