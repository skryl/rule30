import Rule30.PulseNOR

/-!
The state arrives at a previously unreached moving coordinate.
The comparison uses two complete ordinary orbits with the same
payload stream. A finite truncation also gives any prescribed
number of gates on two blank backgrounds.
-/
namespace Rule30.Rotor.Front.Pulse
open Ruler

variable {p : Program} {x z : Bool} {y v : Row} {i t : Nat}

theorem Active.protected (a : Active p i x y) (b : Active p i z v)
    (lt : t<ticks (p i)) (j : Int) (hi : j≤ -2456-↑(width (p i))) :
    frame y t j=frame v t j := by
  induction t generalizing j with
  | zero => rw [origin,origin,a.2 _ (by unfold width at hi;omega),b.2 _ (by unfold width at hi;omega)]
  | succ t ih =>
    by_cases lo : j< -3448-↑(extra (p i))
    · unfold width at hi
      rw [add,add,tick,tick,ih (by omega) j (by unfold width;omega),
        ih (by omega) (j+1) (by unfold width;omega),
        ih (by omega) (j+2) (by unfold width;omega)]
    let k := (j+3448+↑(extra (p i))).toNat
    have l : k<2 := by unfold k;unfold width at hi;omega
    have e := (a.result.2 _ lt k l).trans (b.result.2 _ lt k l).symm
    rw [move,move,shift,shift,show (-3448:Int)+k+ -↑(extra (p i))=j by unfold k;omega] at e
    exact e

theorem before (a : Active p 0 x y) (b : Active p 0 z v) (n : Nat)
    (lt : t<cost ticks p n) (j : Int) (hi : j≤ -2456-↑(cost width p n)) :
    frame y t j=frame v t j := by
  induction n with
  | zero => rw [cost] at lt;omega
  | succ n ih =>
    rw [cost] at hi lt
    by_cases early : t<cost ticks p n
    · exact ih early (by omega)
    have e := (a.orbit n).protected (b.orbit n) (t:=t-cost ticks p n)
      (by omega) (j+↑(cost width p n)) (by omega)
    rw [stage,stage,move,move,shift,shift,← add,← add,
        show cost ticks p n+(t-cost ticks p n)=t by omega,
        show j+↑(cost width p n)+ -↑(cost width p n)=j by omega] at e
    exact e

namespace Nor

def zeros : Payload := fun _ => false

theorem opposite (n : Nat) : result zeros true n≠result zeros false n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [result,result]
    simp [zeros,ih]

/-- Until the output time, every site on or to the left of the
indicated right-moving ray agrees. The output at that time differs. -/
theorem first (n : Nat) :
    (∀ t<1950*n, ∀ j : Int, j≤atSite n-↑(1950*n:Nat)+t →
       run (start zeros true) t j=run (start zeros false) t j) ∧
    run (start zeros true) (1950*n) (atSite n)≠run (start zeros false) (1950*n) (atSite n) := by
  constructor
  · intro t lt j hi
    unfold atSite at hi
    have e := before (initial (program zeros) true) (initial _ false) (2*n)
      (t:=t) (by rw [duration];exact lt) (j-t) (by rw [distance];omega)
    rw [frame,frame,Int.sub_add_cancel] at e
    exact e
  rw [compute,compute];exact opposite n

def finite (b : Payload) (x : Bool) (n : Nat) : Row := fun j =>
  if j< -2457-2468*n then false else start b x j

theorem patch (b : Payload) (x : Bool) (n : Nat) (j : Int)
    (outside : j< -2457-2468*n ∨ 19≤j) : finite b x n j=false := by
  unfold finite
  split
  · rfl
  exact blank _ _ _ (by omega)

theorem replay (b : Payload) (x : Bool) {n k : Nat} (le : k≤n) :
    run (finite b x n) (1950*k) (atSite k)=result b x k := by
  rw [← compute]
  apply light_cone
  intro j lo hi
  exact if_neg (by unfold atSite at lo;omega)

theorem payload (b : Payload) (x : Bool) {n k : Nat} (lt : k<n) :
    run (finite b x n) (1950*k) (atSite k-2)=b k := by
  rw [← stored b x k]
  apply light_cone
  intro j lo hi
  exact if_neg (by unfold atSite at lo;omega)

end Nor
end Rule30.Rotor.Front.Pulse
