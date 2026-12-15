import Rule30.DoubleTapeUpDown

/-! On every return the two literal value bits accept either direction.
The decreasing mode also exposes its zero and performs a conditional
write on a separate persistent cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

def Ready (x : Row) (p : Bool) := Device x p (x 189) (x 188) (x 187) (x 186)
def value (x : Row) := (x 189).toNat+2*(x 188).toNat
def three (x : Row) := value x+4*(x 186).toNat
def cycle (x : Row) (i : Nat) := frame x (16160*i)

variable {x : Row} {p q r t s : Bool}

theorem Device.ready (h : Device x p q r t s) : Ready x p := by
  obtain ⟨_,a,b,c,d⟩ := h.bits
  rw [Ready,a,b,c,d]
  exact h

theorem Device.select (h : Device x p q r t s) :
    Device (toggleCell x 196) (!p) q r t s := by
  have eq : word (!p) q r t s=(word p q r t s ^^^ (2^10:Nat)) := by
    cases p <;> cases q <;> cases r <;> cases t <;> cases s <;> decide
  refine ⟨(install _ _ _ _ _).1,?_,?_⟩
  · intro i hi
    rw [toggleCell,h.2.1 _ hi,eq,Nat.testBit_xor,Nat.testBit_two_pow]
    simp only [show (186:Int)+i=196 ↔ 10=i by omega]
  intro j hj
  simp [toggleCell,h.2.2 _ hj,show j≠196 by omega]

theorem Ready.select (h : Ready x p) : Ready (toggleCell x 196) (!p) :=
  (Device.select h).ready

theorem Ready.next (h : Ready x p) :
    Ready (frame x 16160) p ∧
    value (frame x 16160)=(value x+if p then 1 else 3)%4 := by
  have e := Device.next h
  refine ⟨e.ready,?_⟩
  obtain ⟨_,a,b,_⟩ := e.bits
  rw [value,value,a,b]
  cases p <;> cases x 189 <;> cases x 188 <;> decide

/-- Every cycle has the same interface, so the direction can also
be selected by a one-cell intervention on any later checkpoint. -/
theorem motion (h : Ready x p) (i : Nat) :
    Ready (cycle x i) p ∧
    value (cycle x i)=(value x+(if p then 1 else 3)*i)%4 := by
  induction i with
  | zero =>
    rw [cycle,Nat.mul_zero,Ruler.origin,Nat.mul_zero,Nat.add_zero]
    refine ⟨h,(Nat.mod_eq_of_lt ?_).symm⟩
    unfold value
    cases x 188 <;> cases x 189 <;> decide
  | succ i ih =>
    have e := ih.1.next
    rw [cycle,Nat.mul_succ,add]
    refine ⟨e.1,e.2.trans ?_⟩
    rw [ih.2,Nat.mul_succ,←Nat.add_assoc,Nat.mod_add_mod]

/-- A raw zero flag on the first tick, and the first decrement's
zero test two ticks later. -/
theorem tests (h : Device x false q r true s) :
    frame x 1 187=decide (value x=0) ∧
    frame x 3 187=decide (value x=1) := by
  obtain ⟨_,a,b,c,_⟩ := h.bits
  have high : x 190=false ∧ x 191=false ∧ x 192=true ∧ x 193=false := by
    have f (u v w : Bool) : (word false u v true w).testBit 4=false ∧
        (word false u v true w).testBit 5=false ∧
        (word false u v true w).testBit 6=true ∧
        (word false u v true w).testBit 7=false := by
      cases u <;> cases v <;> cases w <;> decide
    obtain ⟨u,v,w,s⟩ := f q r s
    exact ⟨(h.2.1 4 (by decide)).trans u,(h.2.1 5 (by decide)).trans v,
      (h.2.1 6 (by decide)).trans w,(h.2.1 7 (by decide)).trans s⟩
  obtain ⟨d,e,f,g⟩ := high
  rw [show (3:Nat)=1+1+1 by decide,add,add]
  simp only [tick,value,show (187:Int)+1=188 by decide,show (187:Int)+2=189 by decide,
    show (188:Int)+1=189 by decide,show (188:Int)+2=190 by decide,
    show (189:Int)+1=190 by decide,show (189:Int)+2=191 by decide,
    show (190:Int)+1=191 by decide,show (190:Int)+2=192 by decide,
    show (191:Int)+1=192 by decide,show (191:Int)+2=193 by decide,a,b,c,d,e,f,g]
  cases q <;> cases r <;> decide

/-- Each decrement tests for zero and toggles S exactly when the
new value is zero. The saved state persists between such events. -/
theorem down (h : Device x false q r true s) (i : Nat) :
    let y := cycle x i
    let z := cycle x (i+1)
    value y=(value x+3*i)%4 ∧ value z=(value y+3)%4 ∧
    frame y 1 187=decide (value y=0) ∧ frame y 3 187=decide (value z=0) ∧
    z 186=(y 186 ^^ frame y 3 187) := by
  have active (k : Nat) : cycle x k 187=true := by
    induction k with
    | zero => rw [cycle,Nat.mul_zero,Ruler.origin];exact h.bits.2.2.2.1
    | succ k ih =>
      have e := (Device.next (motion h.ready k).1).bits.2.2.2.1
      rw [cycle,Nat.mul_succ,add]
      exact e.trans (by simp [ih])
  have f := (motion h.ready i).1
  have u := f
  rw [Ready,active] at u
  obtain ⟨a,b⟩ := tests u
  have eq : cycle x (i+1)=frame (cycle x i) 16160 := by
    rw [cycle,cycle,Nat.mul_succ,add]
  have v : value (cycle x (i+1))=(value (cycle x i)+3)%4 := by
    rw [eq];exact f.next.2
  refine ⟨(motion h.ready i).2,v,a,?_,?_⟩
  · rw [b,v,value]
    cases cycle x i 189 <;> cases cycle x i 188 <;> decide
  rw [eq,(Device.next u).bits.2.2.2.2,b,value]
  cases cycle x i 189 <;> cases cycle x i 188 <;> simp [fire]

/-- For P high and T initialized to Q the three physical digits
Q,R,S count upwards modulo eight. -/
theorem up (h : Device x true q r q s) (i : Nat) :
    three (cycle x i)=(three x+i)%8 ∧ cycle x i 187=cycle x i 189 := by
  induction i with
  | zero =>
    rw [cycle,Nat.mul_zero,Ruler.origin,Nat.add_zero]
    obtain ⟨_,a,b,c,d⟩ := h.bits
    rw [three,value,a,b,c,d]
    cases q <;> cases r <;> cases s <;> decide
  | succ i ih =>
    have e := (motion h.ready i).1
    rw [Ready,ih.2] at e
    obtain ⟨_,a,b,c,d⟩ := (Device.next e).bits
    have v : three (frame (cycle x i) 16160)=(three (cycle x i)+1)%8 := by
      rw [three,three,value,value,a,b,d]
      cases cycle x i 189 <;> cases cycle x i 188 <;> cases cycle x i 186 <;> decide
    rw [show cycle x (i+1)=frame (cycle x i) 16160 by rw [cycle,cycle,Nat.mul_succ,add],
      v,ih.1,Nat.mod_add_mod,Nat.add_assoc,c,a]
    simp

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
