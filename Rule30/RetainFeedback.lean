import Rule30.RetainForever

/-!
A retained low write reaches the next high write. After another gap
that high value is read into the same target. At every low visit it
is the XOR of the two preceding stored operands and one fixed bit.
The theorem holds with either operand changed after the write.
-/
namespace Rule30.Rotor.Retain
open Ruler

variable {x y z : Row} {j : Int} {p t : Nat} {s : Slot}

def polarity (x : Row) (j : Int) (p : Nat) (s : Slot) := bias (action x j p) s

theorem Station.transfer (h : Station x j p s) (e : Above y (frame x s.get) j) :
    Above (frame y p) (frame x s.get) j ∧
    frame y p j=(!y j) ∧
    (y j=false → frame y p (j-2)=(y (j-2) ^^ y (j-1) ^^ polarity x j p s)) := by
  obtain ⟨z,a,b⟩ := realize x y j s.get
  have c := (a.after s.get).thenEq e.symm
  have r := c.simple b p
  rw [← add,Nat.add_comm,add] at r
  obtain ⟨d,f⟩ := propagate h.edge a
  have u : reg y j=(reg z j).turn s.begin := b.symm.trans ((h.power.copy a).phase s.begin).1
  have v : reg (frame y p) j=((action x j p).run (reg z j)).turn s.begin := by
    rw [← r,Slot.get,((h.power.copy d).phase s.begin).1,f]
  have first : Above (frame y p) (frame x s.get) j := by
    have q := c.symm.after p
    rw [← add,Nat.add_comm,add] at q
    exact q.thenEq (d.after _)
  refine ⟨first,?_,?_⟩
  · change (reg (frame y p) j).addr=(!(reg y j).addr)
    rw [u,v]
    cases s.begin <;> rfl
  change (reg y j).addr=false → (reg (frame y p) j).high =
    ((reg y j).high ^^ (reg y j).low ^^ polarity x j p s)
  rw [u,v]
  exact (h.clock.values (reg z j)).2.2

/-- All outputs and inputs in this statement are actual cells on the
same rays. The high value at the new write is the XOR of both old
data bits up to a fixed polarity. -/
theorem Station.feedback (h : Station x j p s) (e : Above y (frame x s.endTime) j)
    (lo : y j=false) :
    let q := frame y (s.gap p)
    let w := frame y p
    let r := frame w (s.gap p)
    reg q j=reg y j ∧ w j=true ∧
    w (j-2)=(y (j-2) ^^ y (j-1) ^^ polarity x j p s) ∧
    reg r j=reg w j ∧
    (q (j-3) ^^ frame q 80 (j-3))=y (j-1) ∧
    (r (j-3) ^^ frame r 80 (j-3))=w (j-2) := by
  let q := frame y (s.gap p)
  let w := frame y p
  let r := frame w (s.gap p)
  have e' : Above w (frame x s.endTime) j := by
    have a := e.after p
    rw [← add,Nat.add_comm,add] at a
    exact a.thenEq ((show Above (frame x p) x j from h.edge.2).after _)
  obtain ⟨u,b⟩ := h.keep e
  obtain ⟨v,_⟩ := h.keep e'
  have uu : q j=false := (congrArg Triple.addr u).trans lo
  obtain ⟨_,k,l⟩ := h.transfer b
  have eq : frame q p=r := by
    unfold q r w
    rw [← add,← add,Nat.add_comm]
  change frame q p j=(!q j) at k
  rw [eq,uu] at k
  have mode : w j=true := (congrArg Triple.addr v).symm.trans k
  have z : frame q p (j-2)=(q (j-2) ^^ q (j-1) ^^ polarity x j p s) := l uu
  have a : q (j-2)=y (j-2) := congrArg Triple.high u
  have c : q (j-1)=y (j-1) := congrArg Triple.low u
  have d : r (j-2)=w (j-2) := congrArg Triple.high v
  rw [eq,a,c,d] at z
  refine ⟨u,mode,z,v,?_,?_⟩
  · have h0 := (h.consume e).2.2.2
    rw [reg,Triple.selected] at h0
    simpa only [lo,Bool.false_eq_true,if_false] using h0
  have h1 := (h.consume e').2.2.2
  rw [reg,Triple.selected] at h1
  simpa only [mode,if_true] using h1

/-- Change only the low write. The next high write changes on the same
issue, with the same old high bit, as does the ensuing high read. -/
theorem Station.low_test (h : Station x j p s) (e : Above y (frame x s.endTime) j)
    (lo : y j=false) :
    let z := invert y (j-1)
    let r := frame (frame y p) (s.gap p)
    let t := frame (frame z p) (s.gap p)
    frame y p j=true ∧ frame z p j=true ∧
    frame y p (j-2)≠frame z p (j-2) ∧ r (j-2)≠t (j-2) ∧
    (r (j-3) ^^ frame r 80 (j-3)) ≠ (t (j-3) ^^ frame t 80 (j-3)) := by
  let z := invert y (j-1)
  have same : Above z y j := fun k hk => if_neg (by omega)
  have mode : z j=false := by simp [z,invert,lo,show j≠j-1 by omega]
  obtain ⟨_,a,b,c,_,d⟩ := h.feedback e lo
  obtain ⟨_,f,g,u,_,v⟩ := h.feedback (same.thenEq e) mode
  have diff : frame y p (j-2)≠frame z p (j-2) := by
    rw [b,g]
    have low : z (j-1)=(!y (j-1)) := if_pos rfl
    have high : z (j-2)=y (j-2) := if_neg (by omega)
    rw [low,high]
    cases y (j-2) <;> cases y (j-1) <;> cases polarity x j p s <;> decide
  refine ⟨a,f,diff,?_,?_⟩
  · exact fun eq => diff ((congrArg Triple.high c).symm.trans
      (eq.trans (congrArg Triple.high u)))
  exact fun eq => diff (d.symm.trans (eq.trans v))

end Rule30.Rotor.Retain
