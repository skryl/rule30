import Rule30.WatchHeadRouteCount
import Rule30.Quad.Suffix

/-!
When the two candidate addresses coincide, the physical layout of
the second record is completely independent of the controls. There
is an explicit instance with the gate on ray −5 and data on ray −7.
-/
namespace Rule30.HeadRoute
open Ruler (frame)
open HeadContact (single probe write Reaches Stops)
open Quad.Compact (Suffix)

theorem matched (a b : Bool) {i : Nat} (fit : gap (i+1)=gap i+2) :
    depth a b i=gap i+2 := by simp [depth,fit]

private theorem check (i d : Nat) (p : 0<d)
    (c : Packet.evolve (2^d) (2^i)=2^d ||| 1) : single.distance i=d := by
  have h : Suffix single.seed (-↑d) (2^d) := by
    intro j
    change (2^d:Nat).testBit j=Counter.one (-↑d+↑j)
    by_cases u : d=j
    · simp [u,Nat.testBit_two_pow,Counter.one];omega
    simp [Nat.testBit_two_pow,Counter.one,u,Ne.symm u,show -↑d+↑j≠(0:Int) by omega]
  have k := h.after (2^i)
  rw [c] at k
  have eq (j : Nat) :
      frame single.seed (2^i) (-↑d+↑j)=(single.seed (-↑d+↑j) || decide (j=0)) := by
    have q := k j
    rw [Nat.testBit_or,h,show -↑d+↑(2^i:Nat)+↑j= -↑d+↑j+↑(2^i:Nat) by omega] at q
    have r : (1:Nat).testBit j=decide (j=0) := by
      rw [←show 2^0=(1:Nat) by decide,Nat.testBit_two_pow]
      simp [eq_comm]
    rw [r] at q
    exact q.symm
  have u : Rightmost (frame single.seed (2^i)) single.seed (-↑d) := by
    constructor
    · have f := eq 0
      simp only [Int.natCast_zero,Int.add_zero,decide_true,Bool.or_true] at f
      rw [f,single.start.2 _ (by change -(d:Int)<0;omega)]
      decide
    intro j hj
    have t := eq (j+↑d).toNat
    rw [show -↑d+↑(j+↑d).toNat=j by omega,decide_eq_false (by omega),Bool.or_false] at t
    exact t
  have q := Train.edge single i
  rw [HeadContact.Train.spacing,show single.period=1 by rfl,Nat.one_mul] at q
  have s := q.unique u
  rw [HeadContact.Train.ray,show single.site=0 by rfl] at s
  omega

theorem depths : gap 3=5 ∧ gap 4=7 := by
  have u := check 4 7 (by decide) (by decide +kernel)
  have v := check 5 9 (by decide) (by decide +kernel)
  rw [gap,gap,show 3+1=4 by decide,show 4+1=5 by decide,u,v];decide

theorem common (a b : Bool) {x : Row}
    (h : ∀ k> -7, x k=command a b k) :
    let u := frame x 4 (-5)
    let t := if u then 32 else 16
    u=(a && b) ∧ probe (frame x 16) 0 5=u ∧
    (Stops (frame x 16) 0 5 ↔ u=true) ∧
    (Reaches (frame x 16) 0 7 ↔ u=false) ∧
    frame x t (-7)=(!x (-7)) ∧
    (∀ k> -7, frame x t k=command a b k) ∧
    frame x 32 (-7)=(x (-7) ^^ u) := by
  have f : depth a b 3=7 := by simp [depth,depths]
  have r : Ready a b 3 x := ready_iff.mpr (by rw [f];exact h)
  have v := r.branch
  dsimp only at v ⊢
  rw [ray,depths.1,f] at v
  have q := r.cycle
  dsimp only at q
  rw [f,period] at q
  have d : Loaded a b 4 x := by rw [Loaded,ray,depths.2];exact h
  have z := d.gate
  rw [ray,depths.2] at z
  have k := ready_iff.mp q.1
  rw [f] at k
  refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2,?_⟩
  have e : frame x 4 (-5)=(a && b) := v.1
  rw [e]
  exact ⟨q.2.1,k,z⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem farDepths : gap 8=23 ∧ gap 9=25 := by
  have u := check 9 25 (by decide) (by decide +kernel)
  have v := check 10 27 (by decide) (by decide +kernel)
  rw [gap,gap,show 8+1=9 by decide,show 9+1=10 by decide,u,v];decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem recordDepth : gap 10=27 := by
  have v := check 11 29 (by decide) (by decide +kernel)
  rw [gap,show 10+1=11 by decide,v]

end Rule30.HeadRoute
