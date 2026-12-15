import Rule30.ForwardWitnessGate

/-!
At a genuine zero the next contact is at least three ranks
deeper. The old pair must read 01. At the last short endpoint
the rank is unchanged and the pair cannot read 01.
-/
namespace Rule30.ForwardWitness
open Rotor.Front.Pair.Compass
open Queue (panel data)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk depth AtLevel coast)
open ForwardEdge (At index)
open ForwardRhythm (Active End Hit Read point point_level last unit eight)
open ForwardLocal (lag)
open ForwardDuet (distance)
open ForwardBeat (raw clear)

variable {p : Program} {n O j k T : Nat} {e : Hit} {w : Word} {i : Int} {x : Desk}

theorem gap (h : At p O e.port j T) (l : j+2≤k) :
    e.port.pose.lag<(-2-(panel p).tap k).toNat/2 := by
  have f := h.aligned.high.1
  have a := (panel p).decreasing (show j<j+1 by omega)
  have c := (panel p).decreasing (show j+1<k by omega)
  rw [h.delay,lag,distance,index]
  simp only [index] at f
  dsimp only
  omega

theorem zero (h : Active p O true n (false::w) x i)
    (v : Read (data p).length x i e) : raw (e.out (data p).length) 0=clear := by
  obtain ⟨_,u,_,_,f,a⟩ := h.pop
  obtain rfl := v.unique u
  have l : depth n (false::w)+2≤depth (n+1) w := by
    change 3*n+1+2≤_
    unfold depth
    split <;> omega
  have m := ForwardBeat.openPair p (point_level true (n+1) w)
    (e.out (data p).length).lag (gap f l)
  obtain ⟨_,_,_,k⟩ := a.ready
  rw [raw,Ruler.origin,k,ForwardEdge.film,a.date]
  exact Prod.ext m.1 m.2

theorem terminal (h : End p O true n x i) (v : Read (data p).length x i e) :
    0<e.short ∧ raw (e.out (data p).length) 0≠clear := by
  obtain ⟨_,u,_,m,l,k,_⟩ := h.stop
  obtain rfl := v.unique u
  have a : AtLevel (last true n+(e.long+e.short)) (3*n+2) := by
    refine ⟨27,?_⟩
    rw [m,l,last,eight,unit,Nat.pow_add 2 (3*n) 2]
    change 140*2^(3*n)+(8*(8*2^(3*n))+2*(8*2^(3*n)))=_
    omega
  refine ⟨?_,ForwardBeat.struck (ForwardRhythm.freeze k _ a)⟩
  rw [l]
  exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

end Rule30.ForwardWitness
