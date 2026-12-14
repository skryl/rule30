import Rule30.CompassDuetLane

/-!
The continuously selected high counter is X. In the slower mode,
the physical low Gray record supplies a second bit Y. A low digit
write toggles Y. A higher write increments X and preserves Y.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Gray (Words)

theorem atZero {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) :
    slot p x=2*x ∧ slot p (x+1)=2*x+3 := by
  rw [slot,slot,reverse,h]
  simp;omega

theorem atOne {p : Program} {x : Nat} (h : (upper p x).testBit 0=true) :
    slot p x=2*x+1 ∧ slot p (x+1)=2*x+2 := by
  rw [slot,slot,reverse,h]
  simp;omega

theorem ahead (p : Program) (x : Nat) : slot p x<slot p (x+1) := by
  cases h : (upper p x).testBit 0
  · rw [(atZero h).1,(atZero h).2];omega
  rw [(atOne h).1,(atOne h).2];omega

theorem highDirect (p : Program) (x : Nat) : values (direct p x)=⟨x,0⟩ := by
  rw [values,direct,slot]
  have a : ((upper p x).testBit 0).toNat≤1 := by cases (upper p x).testBit 0 <;> decide
  rw [forward p x a,(low p x a).2.2]
  cases (upper p x).testBit 0 <;> rfl

theorem toggle (p : Program) (x : Nat) :
    values (entry p (2*x))=⟨x,((upper p x).testBit 0).toNat⟩ ∧
    values (entry p (2*x+1))=⟨x,(!(upper p x).testBit 0).toNat⟩ ∧
    values (entry p (2*x+2))=⟨x+1,(!(upper p x).testBit 0).toNat⟩ := by
  have f (y : Nat) : values (entry p (2*y))=⟨y,((upper p y).testBit 0).toNat⟩ := by
    rw [values]
    have g : high (entry p (2*y))=y := forward p y (d:=0) (by decide)
    have u : bit (entry p (2*y))=(!(upper p y).testBit 0) := by
      exact ((low p y (d:=0) (by decide)).2.2).trans (Bool.xor_false _)
    rw [g,u,Bool.not_not]
  refine ⟨f x,?_,by rw [show 2*x+2=2*(x+1) by omega,f,reverse]⟩
  rw [values,forward p x (by decide),(low p x (by decide)).2.2]
  cases (upper p x).testBit 0 <;> rfl

theorem choose {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) :
    direct p x=entry p (2*x) ∧ values (direct p x)=⟨x,0⟩ ∧
      values (direct p (x+1))=⟨x+1,0⟩ ∧
      values (entry p (2*x+1))=⟨x,1⟩ ∧
      values (entry p (2*x+2))=⟨x+1,1⟩ ∧
      direct p (x+1)=entry p (2*x+3) := by
  have v := toggle p x
  rw [h] at v
  exact ⟨by rw [direct,(atZero h).1],highDirect p x,highDirect p (x+1),
    v.2.1,v.2.2,by rw [direct,(atZero h).2]⟩

theorem matched {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) (r : Nat) :
    (upper p (x+2*r)).testBit 0=false ∧ direct p (x+2*r)=entry p (2*x+4*r) := by
  have u := Radix.recurring h r
  exact ⟨u,by rw [(choose u).1,show 2*(x+2*r)=2*x+4*r by omega]⟩

end Rule30.Rotor.Front.Pair.Compass.Duet
