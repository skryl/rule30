import Rule30.BobbinLogicReturnCyclerTwin

/-!
Choose the words between the live populations and after both.
The west-passive instruction has a shared first coordinate and
branches one coordinate later. Its second translation is common.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
open Five (Writes)
open Branch (jump)
set_option Elab.async false
set_option maxRecDepth 16000

theorem keyed (x y v : Digit → Tape) (n : Digit → Nat) (k l : Digit → Digit)
    (d : Digit) (f : ∀r,l (k r)=r)
    (t : ∀r,(x r).length=(y r).length ∧ 1<(x r).length ∧
      x r=k r::(x r).tail ∧ y r=(k r+d)::(y r).tail) :
    ∃ c, ∀ r, Writes (n r) c (x r) (y r) (v r) := by
  let u i := (x (l i)).tail
  let w i := (y (l i)).tail
  have e i : (u i).length=(w i).length := by
    dsimp only [u,w]
    rw [List.length_tail,List.length_tail,(t _).1]
  have z i : 0<(u i).length := by
    dsimp only [u]
    have h := (t (l i)).2.1
    rw [List.length_tail]
    omega
  obtain ⟨c,h⟩ := Five.portsExist u w (fun i => v (l i)) d (fun i => n (l i)) e z
  refine ⟨c,fun r => ?_⟩
  have a := h (k r)
  dsimp only [u,w] at a
  obtain ⟨_,_,b,g⟩ := t r
  rw [f,←b,←g] at a
  exact a

theorem rear (left : Bool) (o : Digit → Op) (n : Digit → Nat) (v : Digit → Tape) :
    ∃ d, ∀ r, Writes (n r) d (lastIn left r (o r)) (close left r (o r)) (v r) := by
  refine keyed _ _ _ _ Five.key Five.inverse 1 Five.recover ?_
  intro r
  obtain ⟨_,_,_,i,j⟩ := fit left r (o r)
  obtain ⟨_,l,f⟩ := openings left r (o r)
  exact ⟨i.trans j.symm,by rw [i,cost];omega,f,l⟩

theorem front (o : Digit → Op) (n : Digit → Nat) (v : Digit → Tape) :
    ∃ c, ∀ r, Writes (n r) c (result r (o r)) (passive false r (o r)) (v r) := by
  refine keyed _ _ _ _ Five.key Five.inverse 0 Five.recover ?_
  intro r
  obtain ⟨_,j,p⟩ := sizes r (o r)
  obtain ⟨_,_,_,a⟩ := Five.headers r
  obtain ⟨_,_,_,b⟩ := labels r
  refine ⟨j.trans (p _).symm,by rw [j,cost];omega,?_,?_⟩
  · rw [result,a];rfl
  · rw [passive,b,(show ∀d : Digit,d+0=d from by decide)];rfl

theorem first (o : Digit → Op) (n : Digit → Nat) (v : Digit → Tape) :
    ∃ c, ∀ r, Writes (n r) c (passive true r (o r)) (active r (o r)) (v r) := by
  let x r := (passive true r (o r)).tail
  let y r := (active r (o r)).tail
  have h r : (x r).length=(y r).length ∧ 1<(x r).length ∧
      x r=Five.put r::(x r).tail ∧ y r=(Five.put r+0)::(y r).tail := by
    obtain ⟨i,_,p⟩ := sizes r (o r)
    obtain ⟨_,_,a,_⟩ := Five.headers r
    obtain ⟨_,_,b,_⟩ := labels r
    dsimp only [x,y]
    refine ⟨by rw [List.length_tail,List.length_tail,i,p],?_,?_,?_⟩
    · rw [List.length_tail,p,cost];omega
    · rw [passive,b];rfl
    · rw [active,a,(show ∀d : Digit,d+0=d from by decide)];rfl
  obtain ⟨w,t⟩ := keyed x y v n Five.put (fun i => Five.inverse (i-1)) 0
    (by decide) h
  obtain ⟨k,l⟩ := Uniform.Reach.common (fun r => (x r).length+n r)
  obtain ⟨c,j,_,z⟩ := Uniform.Reach.one k 0 0 4 w
  have u : (send 4 c).write=4 := by
    rw [Affine.endAt,show Affine.totalOf Affine.jump c=0 from j]
    rfl
  refine ⟨c,fun r => ?_⟩
  have g := Writes.up u ((t r).transfer z (l r))
  have s : 4::x r=passive true r (o r) := by
    dsimp only [x]
    rw [passive,(labels r).2.2.1];rfl
  have a : 4::y r=active r (o r) := by
    dsimp only [y]
    rw [active,(Five.headers r).2.2.1];rfl
  rw [a,s] at g
  exact g

theorem middle (left : Bool) (o : Digit → Op) (n : Digit → Nat) (v : Digit → Tape) :
    ∃ c, ∀ r, Writes (n r) c (middleIn left r (o r)) (middleOut left r (o r)) (v r) := by
  cases left
  · exact first o n v
  · exact front o n v

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
