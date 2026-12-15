import Rule30.ForwardLoomMirrorBoard

/-! The initial row really has disjoint fixed width fields for
the three literals. Only the addressed literal sets its field. -/
namespace Rule30.ForwardLoom.Mirror
open Weave

theorem lower_inside (u v : List Block) (p i : Nat) (h : i<width u) :
    lower (u++v) p i=lower u p i := by
  induction u generalizing p i with
  | nil => simp [width] at h
  | cons a u ih =>
    rw [List.cons_append,lower,lower]
    split
    · rfl
    rw [width] at h
    exact ih _ _ (by omega)

theorem lower_after (u v : List Block) (p i : Nat) :
    lower (u++v) p (width u+i)=lower v (p+offset u) i := by
  induction u generalizing p with
  | nil => rw [width,offset,Nat.zero_add,Nat.add_zero,List.nil_append]
  | cons a u ih =>
    rw [List.cons_append,width,offset,lower,if_neg (by omega),
      show span a+width u+i-span a=width u+i by omega,ih,Nat.add_assoc]

def cellsAt (n q k : Nat) : Int := entry q-loc n q-1-10305*(k:Int)

theorem atPacket (n : Nat) (u : List Test) (a : Test) (v : List Test) (i : Nat)
    (h : i<10305) :
    board n (u++a::v) (cellsAt n (u++a::v).length u.length-i)=
      lower (packet a) (17+236*u.length) i := by
  let vs := u++a::v
  have m : vs.length=u.length+(v.length+1) := by simp [vs]
  have k : i<width (packet a) := by rw [(tests a false).1]; exact h
  have e : loc n vs.length+(cellsAt n vs.length u.length-↑i)=
      entry vs.length-1-↑(width (line u)+i) := by
    rw [cellsAt,(line_size u).1];omega
  change board n vs (cellsAt n vs.length u.length-i)=_
  rw [board,HiddenTile.Fir.view,e,field,seed,if_neg (by rw [(line_size u).1];unfold entry;omega),
    place,if_pos (by omega),
    show (entry vs.length-1-(entry vs.length-1-↑(width (line u)+i))).toNat=
      width (line u)+i by omega,
    show blocks vs=line u++(packet a++blocks v) by
      simp [vs,blocks,line,List.flatMap_append,List.append_assoc],
    lower_after,lower_inside _ _ _ _ k,(line_size u).2]

theorem literals (n : Nat) (u : List Test) (a : Test) (v : List Test) :
    let x := board n (u++a::v)
    let j := cellsAt n (u++a::v).length u.length
    let p := 17+236*u.length
    (∀ i : Nat,i<2535 → x (j-i)=lower (put a.a) p i) ∧
    (∀ i : Nat,i<3885 → x (j-↑(2535+i))=lower (triple a.b) (p+54) i) ∧
    (∀ i : Nat,i<3885 → x (j-↑(6420+i))=lower (triple a.c) (p+145) i) := by
  dsimp only
  have l := reset a.a false
  have b := triple_size a.b
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [atPacket _ _ _ _ _ (by omega),packet,List.append_assoc,lower_inside]
    omega
  · intro i hi
    rw [atPacket _ _ _ _ _ (by omega),packet,List.append_assoc,←l.1,
      lower_after,l.2.1,lower_inside]
    omega
  intro i hi
  have e : 6420=width (put a.a++triple a.b) := by rw [width_add,l.1,b.1]
  rw [atPacket _ _ _ _ _ (by omega),packet,e,lower_after,offset_add,l.2.1,b.2]

end Rule30.ForwardLoom.Mirror
