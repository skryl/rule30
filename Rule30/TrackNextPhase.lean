import Rule30.TrackNextPrimer

namespace Rule30.TrackNext
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)
open TrackStripe (clockOf tap)

def site (u : Word) (t j : Nat) := edge u-↑(depth u (j+1))+↑t
def ray (u : Word) (t j : Nat) := run (input u) t (site u t j)

theorem stepRay (u : Word) (t j : Nat) :
    let q := clockOf u
    ray u (2*t+1) j=(q.row t (q.tap j) ^^
      (q.row t (q.tap j+1) || q.row t (q.tap j+2))) := by
  dsimp only
  rw [ray,run,step,localRule,TrackStripe.tap]
  unfold Queue.Fast.Clock.row
  rw [show (clockOf u).P=2 by rfl]
  unfold Ruler.frame site;congr 3 <;> omega

/-- At any subphase, a step of 2F in physical time and space
toggles the literal bit on the first deeper station. -/
theorem shift (u : Word) (t j k : Nat) :
    ray u (t+2^(j+1)*k) j=(ray u t j ^^ decide (k%2=1)) := by
  let q := clockOf u
  have y := q.stride (t/2) j k
  have z := q.periodic (t/2) j k
  have x : 2^(j+1)*k=2*(2^j*k) := by
    rw [Nat.pow_succ,Nat.mul_comm (2^j),Nat.mul_assoc]
  rcases show t=2*(t/2) ∨ t=2*(t/2)+1 by omega with e|e
  · have w : t+2^(j+1)*k=2*(t/2+2^j*k) := by rw [x,Nat.mul_add];omega
    have d (n : Nat) : ray u (2*n) j=q.row n (q.tap j) := rfl
    rw [w,d,y,show ray u t j=q.row (t/2) (q.tap j) from
      (congrArg (fun a => ray u a j) e).trans (d _)]
  have w : t+2^(j+1)*k=2*(t/2+2^j*k)+1 := by rw [x,Nat.mul_add];omega
  have v := stepRay u (t/2) j
  rw [←e] at v
  rw [w,stepRay,v]
  rw [y,z _ (by unfold q;omega),z _ (by unfold q;omega)]
  exact (show ∀a b c : Bool,((a ^^ b) ^^ c)=((a ^^ c) ^^ b) by decide) _ _ _

theorem folded (u : Word) (a j : Nat) :
    raw u a (depth u (j+1))=ray u (a+delay (depth u (j+1))) j := by
  unfold raw TrackStripe.origin ray site;congr 1;omega

end Rule30.TrackNext
