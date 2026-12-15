import Rule30.DoubleTapeSeparation

/-! A recurrent write with a free target and an entirely free lower
half-row. Changing the high bit of B changes the operation on the
target. The whole region above the target returns each time. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler
open Transit.Front (Rays)

def Driver (x : Row) (v : Bool) := ∀ j≥178, x j=twin v j

variable {x : Row} {v : Bool}

theorem Driver.load (base : Row) (v w : Bool) :
    Driver (attach base (twin v) 177 w) v ∧ attach base (twin v) 177 w 177=w ∧
      ∀ j<177, attach base (twin v) 177 w j=base j := by
  refine ⟨fun _ hj => if_pos (by omega),by simp [attach],?_⟩
  intro j hj
  rw [attach,if_neg (by omega),if_neg (by omega)]

theorem Driver.select (h : Driver x v) : Driver (toggleCell x 184) (!v) := by
  intro j hj
  rw [toggleCell,h _ hj]
  by_cases eq : j=184
  · subst j
    rw [decide_eq_true rfl,Bool.xor_true,(twin.ready v).1.1.bits.2,(twin.ready (!v)).1.1.bits.2]
  rw [decide_eq_false eq,Bool.xor_false]
  cases v
  · exact twin.only _ eq
  exact (twin.only _ eq).symm

private theorem boundary (v : Bool) :
    Rightmost (cycle (twin v) 64) (twin v) (if v then 177 else 170) := by
  obtain ⟨a,g⟩ := machine.rays true v false
  rw [←twin.seventh v g]
  exact g 6

theorem Driver.next (h : Driver x v) :
    Driver (cycle x 64) v ∧ cycle x 64 177=(x 177 ^^ v) := by
  have b := boundary v
  constructor
  · intro j hj
    exact (Ruler.same h (16160*64) j hj).trans (b.2 _ (by split <;> omega))
  let y := attach x (twin v) 177 (x 177)
  have eq (j : Int) (hj : 177≤j) : x j=y j := by
    by_cases same : 177=j
    · subst j
      simp [y,attach]
    rw [show y j=twin v j from if_pos (by omega)]
    exact h _ (by omega)
  have result : (twin v 177 ^^ cycle (twin v) 64 177)=v := by
    cases v
    · rw [b.2 _ (by decide)]
      simp
    exact (show ∀ a c : Bool, c≠a → (a ^^ c)=true by decide) _ _ b.1
  exact (Ruler.same eq (16160*64) 177 (by decide)).trans
    ((attach.response x (twin v) 177 (x 177) (16160*64)).trans
      (congrArg (fun z => x 177 ^^ z) result))

theorem Driver.persist (h : Driver x v) (n : Nat) : Driver (cycle x (64*n)) v := by
  induction n with
  | zero => rw [Nat.mul_zero,cycle,Nat.mul_zero,Ruler.origin];exact h
  | succ n ih => rw [Nat.mul_succ,cycle.plus];exact ih.next.1

theorem Driver.observe (h : Driver x v) :
    value x=3 ∧ second x=1+2*v.toNat ∧
    value (frame x 16160)=0 ∧ second (frame x 16160)=2*v.toNat ∧
    frame x 16184 182=decide (second (frame x 16160)=0) := by
  have p := (twin.ready v).1.1
  have z : second (frame x 16160)=2*v.toNat := by
    rw [second,Ruler.same h 16160 185 (by decide),Ruler.same h 16160 184 (by decide),
      p.next.bits.1,p.next.bits.2]
    cases v <;> decide
  refine ⟨?_,?_,?_,z,?_⟩
  · rw [value,h _ (by decide),h _ (by decide),p.high.bits.2.1,p.high.bits.2.2.1];rfl
  · rw [second,h _ (by decide),h _ (by decide),p.bits.1,p.bits.2];rfl
  · rw [value,Ruler.same h 16160 189 (by decide),Ruler.same h 16160 188 (by decide),
      p.next.high.bits.2.1,p.next.high.bits.2.2.1];rfl
  have e := (twin.first v).1
  rw [pulse.time,Nat.mul_zero,cycle,Nat.mul_zero,Ruler.origin] at e
  rw [Ruler.same h 16184 182 (by decide),e,z]
  cases v <;> decide

/-- Every copy of this upper configuration tests the new B and uses
the negative of that pulse as the enable of a free memory cell. -/
theorem Driver.write (h : Driver x v) (n : Nat) :
    let y := cycle x (64*n)
    let z := cycle x (64*n+1)
    let next := cycle x (64*(n+1))
    value y=3 ∧ second y=1+2*v.toNat ∧ value z=0 ∧ second z=2*v.toNat ∧
    frame y 16184 182=decide (second z=0) ∧
    next 177=(y 177 ^^ (!frame y 16184 182)) ∧
    ∀ j≥178, next j=y j := by
  have t := h.persist n
  obtain ⟨a,b,c,d,e⟩ := t.observe
  rw [cycle.successor x (64*n),Nat.mul_succ,cycle.plus x (64*n) 64]
  refine ⟨a,b,c,d,e,?_,fun j hj => (t.next.1 _ hj).trans (t _ hj).symm⟩
  rw [t.next.2,e,d,show (!decide (2*v.toNat=0))=v by cases v <;> decide]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
