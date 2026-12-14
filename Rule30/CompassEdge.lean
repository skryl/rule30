import Rule30.CompassRecord

/-!
One more pair of histories is common before the live operands
arrive. It permits two independently selected raw control cells.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Ruler

dispatchCutCertificate wideRight 2260 838860 0 1 0 12 10 10 10 0 1 0 60 16

variable {x : Row} {t : Nat} {b : Int}

private theorem wider (h : Lane .right x t b) :
    Clean x t 10 (b-9+2) := by
  have u := Leg.entry (l:=.stayRight) h
  have a : Mark (⟨0,1,0⟩) 12 2260 x (b-9+2) := by
    refine ⟨?_,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
    intro j hj
    have e := u.1 (2+j) (show 2+j<14 by omega)
    change x (b-9+↑(2+j:Nat))=(9043:Nat).testBit (2+j) at e
    rw [show b-9+↑(2+j:Nat)=b-9+2+j by omega,← Nat.testBit_shiftRight] at e
    exact e
  have v := (wideRight _ _ a).2
  have e := h.1
  change (95+b+11*t)%101=90 at e
  intro j lo k hi
  by_cases earlier : k<b-9+2
  · exact (Leg.travel .stayRight h).2 j lo k earlier
  let i := (k-(b-9+2)).toNat
  have p : i<2 := by unfold i;omega
  have test (j : Fin 10) (i : Fin 2) :
      (838860:Nat).testBit (2*j.val+i.val)=bit (83+i.val+11*j.val) := by
    decide +revert +kernel
  rw [show k=b-9+2+i by unfold i;omega,v j lo i p,Nat.testBit_shiftRight,
    show wideRight_drive=838860 by rfl,test ⟨j,lo⟩ ⟨i,p⟩,stock]
  apply bit.same
  simp only
  omega

theorem advance (h : Lane .right x t b) (k : Nat) :
    Clean x t (10*k) (b-9*k+2) := by
  induction k with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    rw [Nat.mul_succ,show b-9*↑(k+1:Nat)+2=b-9*k-9+2 by omega]
    exact ih.join (wider (h.right k).1) (by omega)

def edge (t : Nat) := if t<950 then stock t (-655) else decide (t=951)
def side (t : Nat) := if t<950 then stock t (-656) else decide (t=951)

theorem last (h : Live x) :
    run x 950 294=false ∧ run x 950 295=false ∧
    run x 951 295=true ∧ run x 951 296=true ∧ run x 952 296=false := by
  obtain ⟨_,p,q,r,s,_,_,_,_,u,_⟩ := cascade h.tape
  refine ⟨q,r,?_,?_,u⟩
  · change (run x 950 294 ^^ (run x 950 295 || run x 950 296))=true
    rw [q,r,s]
    rfl
  change (run x 950 295 ^^ (run x 950 296 || run x 950 297))=true
  rw [r,s]
  simp

theorem common (h : Live x) (t : Nat) (lt : t<950) (j : Int) (lo : -657≤j) (hi : j≤ -655) :
    frame x t j=stock t j := by
  have a : Lane .right (Compass.full false x) 0 197 := h.1.noKick
  rw [copy h.tape t j lo]
  simpa only [Nat.zero_add] using advance a 95 t lt j (by omega)

theorem side_ok (h : Live x) (t : Nat) (lt : t≤952) :
    frame x t (-656)=side t := by
  rw [side]
  split
  · exact common h _ (by omega) _ (by decide) (by decide)
  rcases (show t=950 ∨ t=951 ∨ t=952 by omega) with rfl|rfl|rfl
  · exact (last h).1
  · exact (last h).2.2.1
  · exact (last h).2.2.2.2

theorem edge_ok (h : Live x) (t : Nat) (lt : t<952) :
    frame x t (-655)=edge t := by
  rw [edge]
  split
  · exact common h _ (by omega) _ (by decide) (by decide)
  rcases (show t=950 ∨ t=951 by omega) with rfl|rfl
  · exact (last h).2.1
  · exact (last h).2.2.2.1

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
