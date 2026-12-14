import Rule30.CompassDuetEncoding

/-!
At common dates two unedited orbits reach the same rank with the
same registers and higher program. At one shared laboratory site
and tick they choose different updates. The programs return to
this comparison after two or four commands respectively.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Ruler (frame)

theorem synchronized {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) (r : Nat) :
    elapsed false p x (2*r)=elapsed true p x (4*r) ∧
      state false p x (2*r)=entry p (2*(x+2*r)) ∧
      state true p x (4*r)=entry p (2*(x+2*r)) := by
  have f : state false p x (2*r)=entry p (2*(x+2*r)) := (choose (matched h r).1).1
  have g : state true p x (4*r)=entry p (2*(x+2*r)) := by
    rw [show 2*(x+2*r)=2*x+4*r by omega];rfl
  exact ⟨by rw [duration h,duration h,f,g],f,g⟩

theorem together {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) (r : Nat) :
    let t := elapsed false p x (2*r)
    let v := x+2*r
    let n := entry p (2*v)
    returns (row false p x) (2*r) t ∧ returns (row true p x) (4*r) t ∧
      frame (row false p x) t=(device false).row n ∧
      frame (row true p x) t=(device true).row n ∧
      Rule30.run (row false p x) (t+14336) ((t:Int)+14318)=true ∧
      Rule30.run (row true p x) (t+14336) ((t:Int)+14318)=false := by
  obtain ⟨e,u,v⟩ := synchronized h r
  let t := elapsed false p x (2*r)
  have a := (reaches h false (2*r)).2
  have b := (reaches h true (4*r)).2
  rw [u] at a
  rw [←e,v] at b
  have f (m : Bool) :
      Rule30.run (row m p x) (t+14336) ((t:Int)+14318)=(!m) := by
    have j : frame (row m p x) t=(device m).row (entry p (2*(x+2*r))) := by
      cases m
      · exact a
      exact b
    have g := gate m p (x+2*r)
    rw [(matched h r).1] at g
    have z : frame (row m p x) (t+14336) (-18)=(!m) := by
      rw [Ruler.add,j]
      change Rule30.run _ 14336 14318=_
      rw [g];simp
    rw [frame,show (-18:Int)+↑(t+14336:Nat)=(t:Int)+14318 by omega] at z
    exact z
  exact ⟨(recognizedReturns h false _ _).mpr rfl,(recognizedReturns h true _ _).mpr e,
    a,b,f false,f true⟩

theorem outcomes {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) (r : Nat) :
    let v := x+2*r
    values (state false p x (2*r))=⟨v,0⟩ ∧
      values (state true p x (4*r))=⟨v,0⟩ ∧
      values (state false p x (2*r+1))=⟨v+1,0⟩ ∧
      values (state true p x (4*r+1))=⟨v,1⟩ ∧
      values (state true p x (4*r+2))=⟨v+1,1⟩ ∧
      state false p x (2*r+1)=state true p x (4*r+3) := by
  obtain ⟨_,a,b⟩ := synchronized h r
  obtain ⟨e,u,v,g,z,t⟩ := choose (matched h r).1
  rw [e] at u
  dsimp only
  rw [a,b]
  have f (j : Nat) : state true p x (4*r+j)=entry p (2*(x+2*r)+j) := by
    rw [show 2*(x+2*r)+j=2*x+(4*r+j) by omega];rfl
  have w : state false p x (2*r+1)=direct p (x+2*r+1) := by
    rw [Nat.add_assoc x];rfl
  rw [f,f,f,w]
  exact ⟨u,u,v,g,z,t⟩

end Rule30.Rotor.Front.Pair.Compass.Duet
