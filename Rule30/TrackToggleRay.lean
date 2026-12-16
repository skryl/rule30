import Rule30.TrackToggleReceiver

namespace Rule30.TrackToggle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open TrackNext (site ray)

/-- At every interruption the outgoing bit agrees with the change
since the first visit on an actual Rule 30 ray, at any common lag. -/
theorem witness (u : Word) (j m lag : Nat) :
    let a := 2^j*(2*m+1)
    ray u (a+lag) j =
      (ray u (2^j+lag) j ^^ visits u (stop u a) (a-1)) := by
  dsimp only
  rw [stop,rank (location ..),visit,
    show 2^j*(2*m+1)+lag=2^j+lag+2^(j+1)*m by
      rw [Nat.mul_add,Nat.pow_succ,Nat.mul_assoc];omega,
    TrackNext.shift]

variable {u : Word} (h : u≠[])

include h in
theorem paired (j m : Nat) :
    let a := 2^j*(2*m+1)
    let k := delay (depth u j)
    let b := visits u (stop u a) (a-1)
    let i := origin u a-↑k
    let t := a+k
    let z := site u t j
    (node u (t+1) i).core.aux.left=.send b ∧
    z≤i ∧ run (input u) t z=(ray u (2^j+k) j ^^ b) ∧
    run (input u) (t+2^(j+1)) (z+↑(2^(j+1):Nat))= !run (input u) t z ∧
    ∀y : Row,Rightmost y (run (input u) t) z →
      run y (2^(j+1)) (z+↑(2^(j+1):Nat))=run (input u) t z := by
  dsimp only
  let a := 2^j*(2*m+1)
  let k := delay (depth u j)
  have w : 0<a := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have p : stop u a≤2*k := by
    unfold stop a k;rw [rank (location ..)];unfold delay;omega
  have o : (cross u a k).left=.send (visits u (stop u a) (a-1)) := by
    have v := (all h (a-1) k).2
    rw [output,reply,Nat.sub_add_cancel w,if_pos p] at v;exact v
  have l : site u (a+k) j≤origin u a-↑k := by
    have z : depth u j<depth u (j+1) := TrackStripe.growing u (Nat.lt_succ_self j)
    unfold site origin k delay;omega
  have r : site u (a+k) j+↑(2^(j+1):Nat)=site u (a+k+2^(j+1)) j := by
    unfold site;omega
  have v := TrackNext.shift u (a+k) j 1
  rw [Nat.mul_one,decide_eq_true (by decide),Bool.xor_true] at v
  refine ⟨?_,l,witness u j m k,?_,?_⟩
  · rw [node,core,delayed];exact o
  · rw [←show a=2^j*(2*m+1) from rfl,←show k=delay (depth u j) from rfl,r];exact v
  intro y e
  have f := TrackNext.flip u (a+k) j (2^(j+1)) y e
  rw [v,Bool.not_not,←r] at f;exact f

end Rule30.TrackToggle
