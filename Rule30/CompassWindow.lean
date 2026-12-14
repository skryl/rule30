import Rule30.CompassProbe

/-!
A late selection can expose its result to a prearranged controller.
To prepare the controller independently of the count, the two adjacent
histories have to agree at every earlier tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass
open Ruler

variable {p : Program} {i c t : Nat} {x : Row} {b : Int}

dispatchCutCertificate stepRight 4521 888205 0 1 0 13 10 10 10 0 1 0 60 16

private theorem near (h : Lane .right x t b) :
    Clean x t 10 (b-9+1) := by
  have u := Leg.entry (l:=.stayRight) h
  have a : Mark (⟨0,1,0⟩) 13 4521 x (b-9+1) := by
    refine ⟨?_,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
    intro j hj
    have e := u.1 (1+j) (show 1+j<14 by omega)
    change x (b-9+↑(1+j:Nat))=(9043:Nat).testBit (1+j) at e
    rw [show b-9+↑(1+j:Nat)=b-9+1+j by omega,← Nat.testBit_shiftRight] at e
    exact e
  have v := (stepRight _ _ a).2
  have e := h.1
  change (95+b+11*t)%101=90 at e
  intro j lo k hi
  by_cases earlier : k<b-9+2
  · exact (Leg.travel .stayRight h).2 j lo k earlier
  rw [show k=b-9+1+↑(1:Nat) by omega,v j lo 1 (by decide),Nat.testBit_shiftRight]
  have test (j : Fin 10) : (888205:Nat).testBit (2*j.val+1)=bit (83+11*j.val) := by
    decide +revert +kernel
  rw [show stepRight_drive=888205 by rfl,test ⟨j,lo⟩,stock]
  apply bit.same
  simp only
  omega

theorem Lane.margin (h : Lane .right x t b) (k : Nat) :
    Clean x t (10*k) (b-9*k+1) := by
  induction k with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    rw [Nat.mul_succ,show b-9*↑(k+1:Nat)+1=b-9*k-9+1 by omega]
    exact ih.join (near (h.right k).1) (by omega)

theorem Active.common (h : Active p i c x) (q : Nat) (lo : 9*q+3≤c)
    (t : Nat) (le : t≤10*Compass.probe q) (j : Int) (low : -1≤j) (high : j≤0) :
    frame x t j=(stock t j ^^ (p i && decide (j= -1))) := by
  by_cases lt : t<10*Compass.probe q
  · have r := h.1.noKick
    rw [form,if_neg (by omega),gap,if_neg (by omega)] at r
    rw [h.retain _ _ low,r.margin (Compass.probe q) t lt j (by unfold Compass.probe;omega),Nat.zero_add]
  rw [show t=10*Compass.probe q by omega]
  exact h.before (by omega) _ _ low (by unfold ray Compass.probe;omega)

end Rule30.Rotor.Front.Pair.Compass
