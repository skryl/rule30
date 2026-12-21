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
    ∃ d, ∀ r, Writes (n r) d (lastIn left r (o r)) (close r (o r)) (v r) := by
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

theorem common (u w : Digit → Tape) (n : Digit → Nat) (v : Digit → Tape)
    (a : ∀r, u r=4::Five.put r::(u r).drop 2)
    (b : ∀r, w r=4::Five.put r::(w r).drop 2)
    (l : ∀r, (u r).length=(w r).length ∧ 2<(u r).length) :
    ∃ c, ∀ r, Writes (n r) c (u r) (w r) (v r) := by
  let x r := (u r).tail
  let y r := (w r).tail
  have h r : (x r).length=(y r).length ∧ 1<(x r).length ∧
      x r=Five.put r::(x r).tail ∧ y r=(Five.put r+0)::(y r).tail := by
    obtain ⟨e,g⟩ := l r
    dsimp only [x,y]
    refine ⟨by rw [List.length_tail,List.length_tail,e],?_,?_,?_⟩
    · rw [List.length_tail];omega
    · rw [a r];rfl
    · rw [b r,(show ∀d : Digit,d+0=d from by decide)];rfl
  obtain ⟨d,t⟩ := keyed x y v n Five.put (fun i => Five.inverse (i-1)) 0
    (by decide) h
  obtain ⟨k,f⟩ := Uniform.Reach.common (fun r => (x r).length+n r)
  obtain ⟨c,j,_,z⟩ := Uniform.Reach.one k 0 0 4 d
  have g : (send 4 c).write=4 := by
    rw [Affine.endAt,show Affine.totalOf Affine.jump c=0 from j]
    rfl
  refine ⟨c,fun r => ?_⟩
  have p := Writes.up g ((t r).transfer z (f r))
  have q : 4::x r=u r := by dsimp only [x];rw [a r];rfl
  have e : 4::y r=w r := by dsimp only [y];rw [b r];rfl
  rw [q,e] at p
  exact p

theorem first (o : Digit → Op) (n : Digit → Nat) (v : Digit → Tape) :
    ∃ c, ∀ r, Writes (n r) c (passive true r (o r)) (active r (o r)) (v r) := by
  refine common _ _ _ _ (fun r => startPassive _ _) (fun r => startActive _ _) ?_
  intro r
  obtain ⟨i,_,p⟩ := sizes r (o r)
  exact ⟨(p _).trans i.symm,by rw [p,cost];omega⟩

theorem inlet (left : Bool) (o : Digit → Op) (n : Digit → Nat) (v : Digit → Tape) :
    ∃ c, ∀ r, Writes (n r) c (marker r (o r)) (enter left r (o r)) (v r) := by
  refine common _ _ _ _ (fun r => startMarker _ _) (fun r => startEnter _ _ _) ?_
  intro r
  exact ⟨(markerSize _ _).trans (fit left r (o r)).1.symm,by rw [markerSize,cost];omega⟩

theorem middle (left : Bool) (o : Digit → Op) (n : Digit → Nat) (v : Digit → Tape) :
    ∃ c, ∀ r, Writes (n r) c (middleIn left r (o r)) (middleOut left r (o r)) (v r) := by
  cases left
  · exact first o n v
  · exact front o n v

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin
