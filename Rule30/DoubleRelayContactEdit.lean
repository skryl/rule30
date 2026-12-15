import Rule30.DoubleRelayContactRead

/-!
The two actual +34 writes are the incoming low digits of the next
command. A one-cell intervention at that date can change either
digit. The following boundary carries a valid alternative balance.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
open Ruler Packet

def put (x : Row) (a b : Bool) : Row :=
  fun j => if j= -1 then a else if j= -2 then b else x j

def other (m y : Nat) (d : Bool) := alternate true (2*m) y d
def replace (x : Row) (y : Nat) (d : Bool) := put x (bit y ^^ d) (!bit (y/2))
def site (d : Bool) : Int := if d then -1 else -2
def fault (x : Row) (d : Bool) := Recurrent.toggle (write x) (site d)
def later (x : Row) (d : Bool) := frame (fault x d) 478

variable {x z : Row} {r y m : Nat} {a b : Bool}

theorem install (h : Installed x true (2*m) y) (a b : Bool) :
    Installed (put x a b) true (2*m) (value true (2*m) a b) := by
  obtain ⟨t,l,p⟩ := fits true (2*m) a b
  refine ⟨?_,t,?_⟩
  · constructor
    · rw [put,if_neg (by omega),if_neg (by omega),h.edge.one]
    intro j hj
    rw [put,if_neg (by omega),if_neg (by omega),h.edge.west _ hj]
  rw [l,p]
  let z : Row := fun j => (word true a b).testBit (j+2).toNat
  have g : Code z true a b := fun _ _ => rfl
  intro j hj
  rw [←g _ hj]
  rcases (show j= -1 ∨ j= -2 ∨ 0≤j by omega) with rfl | rfl | f
  · exact g.bits.2.1.symm
  · exact g.bits.2.2.symm
  rw [put,if_neg (by omega),if_neg (by omega),h.body.east g _ f]

theorem Ready.change (h : Ready x r m y) (d : Bool) :
    Ready (replace x y d) r m (other m y d) := by
  obtain ⟨u,v,g,p⟩ := h
  refine ⟨_,install v _ _,?_,?_⟩
  · intro j hj
    rw [replace,put,put,g j hj]
  intro j hj
  rw [replace,put,if_neg (by unfold aim;omega),if_neg (by unfold aim;omega),p j hj]

theorem Ready.copy (h : Ready x r m y) (e : Edge z (512*(2*m)+3))
    (g : ∀ j≥ -2, z j=x j) : Ready z r m y := by
  obtain ⟨u,v,f,p⟩ := h
  let w : Row := fun j => if j< -2 then z j else u j
  refine ⟨w,⟨?_,v.band,?_⟩,?_,?_⟩
  · constructor
    · rw [show w (-↑(512*(2*m)+3:Nat))=z (-↑(512*(2*m)+3:Nat)) from if_pos (by omega),e.one]
    intro j hj
    exact (if_pos (by omega : j< -2)).trans (e.west _ hj)
  · intro j hj
    exact (if_neg (by omega : ¬j< -2)).trans (v.body j hj)
  · intro j hj
    unfold w
    split
    · rfl
    exact (g j (by omega)).trans (f _ hj)
  intro i hi
  rw [g _ (by unfold aim;omega),p _ hi]

theorem Ready.written (h : Ready x (r+1) m y) (d : Bool) :
    ∀ j≥ -2, fault x d j=write (replace x y d) j := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := h.open
  obtain ⟨_,_,_,_,_,_,l,p⟩ := (h.change d).open
  have v : bit (other m y d)=(bit y ^^ d) := (fits true (2*m) (bit y ^^ d) (!bit (y/2))).2.1
  have w : bit (other m y d/2)=(!bit (y/2)) := (fits true (2*m) (bit y ^^ d) (!bit (y/2))).2.2
  rw [v] at l
  rw [v,w] at p
  intro j hj
  rcases (show j= -1 ∨ j= -2 ∨ 0≤j by omega) with rfl | rfl | f
  · change (if (-1:Int)=site d then !low (write x) else low (write x))=low (write (replace x y d))
    rw [a,l]
    cases bit y <;> cases d <;> simp [site]
  · change (if (-2:Int)=site d then !high (write x) else high (write x))=high (write (replace x y d))
    rw [b,p]
    cases bit y <;> cases bit (y/2) <;> cases d <;> simp [site]
  rw [fault,Recurrent.toggle,if_neg (by unfold site;split <;> omega)]
  apply Ruler.same (a:=0) _ 34 _ f
  intro i hi
  rw [replace,put,if_neg (by omega),if_neg (by omega)]

theorem Ready.fault (h : Ready x (r+1) m y) (d : Bool) :
    Ready (later x d) r (m+1) (other m y d+1) := by
  apply (h.change d).step.copy
  · rw [show 512*(2*(m+1))+3=512*(2*m)+3+2*34+2*478 by omega,later,Contact.fault,write]
    exact ((h.edge.many 34).toggle _ (by unfold site;split <;> omega)).many 478
  intro j hj
  rw [later,show 512=34+478 by rfl,Ruler.add]
  exact Ruler.same (h.written d) 478 j hj

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
