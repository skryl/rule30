import Rule30.GridFeedbackCount

/-!
The first generated result is an arbitrary four-input function.
It is used for the write at site 1 and again at site 3, where it
controls the dependence of two other gates. Both new operands of
the lateral gate at site 2 range freely for this same program.
-/
namespace Rule30.Grid.Feedback
open Logic (Key Input awake twoLink truthIndex value)
open Product (Mask applyGate)
open Wire (Digits)
open Wire.Head (flip)

theorem first (k : Key) (s : Input) (w : Digits) :
    let x := turn k s w 0
    let y := turn k s w 1
    let z := turn k s w 2
    let f := value k s
    x 1=f ∧ twoLink x ∧ y 1=(f ^^ Logic.source x) ∧ y 3=f ∧
      localUse y= !f ∧ reuse y=(f || y 2) ∧
      run (install k s w) 52 2=(y 1 ^^ (f || y 2)) ∧
      z 1=(y (-1) ^^ ((f || y 2) && (y 1 ^^ !y 0))) := by
  obtain ⟨a,b,c,_⟩ := ready k s w
  have e : turn k s w 0 1=value k s := a
  have g : awake (turn k s w 0)=true := b
  have l : left (turn k s w 0)=false := c
  have r := (runs k s w 0).2.1
  rw [e,l,Bool.xor_false] at r
  have m : reuse (turn k s w 1)=(value k s || turn k s w 1 2) := by
    rw [reuse_test,awake,r,Bool.or_comm]
  refine ⟨a,(Logic.exact_test _).mpr b,?_,r,?_,m,?_,?_⟩
  · rw [next,(Logic.carry_two _ g).1,e]
  · rw [local_test,r]
  · change (turn k s w 1 1 ^^ awake (turn k s w 1))=_
    rw [←reuse_test,m]
  rw [next k s w 1,register,update,←reuse_test,m]

theorem first_flip (k : Key) (s : Input) (w : Digits) :
    let y := turn k s w 1
    let z := turn k s (flip w 0) 1
    y 3=z 3 ∧ y 2≠z 2 ∧ (reuse y ^^ reuse z)= !value k s := by
  have e : turn k s w 0 1=value k s := (ready k s w).1
  have a : left (turn k s w 0)=false := (ready k s w).2.2.1
  have g := (first_digit k s w 0).2
  rw [a,e,Bool.xor_false] at g
  exact g

theorem diagnostic_start (k : Key) (s : Input) (w : Digits) :
    let x := turn k s w 0
    let y := turn k s w 1
    let z := run (invert x 1) 2
    z 1= !y 1 ∧ z 3= !y 3 ∧ localUse z= !localUse y ∧
      (reuse y ^^ reuse z)= !(x 0 ^^ !x 2) := by
  let x := turn k s w 0
  have a : awake x=true := (ready k s w).2.1
  have b : right x= !x 2 := (ready k s w).2.2.2
  obtain ⟨g,d,_,t,r⟩ := controls x
  rw [a] at g
  rw [b] at r
  dsimp only
  rw [next]
  exact ⟨(show ∀ a b : Bool,(a ^^ b)=true → b= !a by decide) _ _ g,d,t,r⟩

theorem free (k : Key) (s : Input) (w : Digits) (a b : Bool) :
    ∃ v : Digits,Apart v w 0 1 ∧
      let y := turn k s v 1
      y 1=a ∧ y 2=b ∧ y 3=value k s ∧
      run (install k s v) 52 2=(a ^^ (value k s || b)) ∧
      reuse y=(value k s || b) := by
  obtain ⟨v,p,_,g,h,_⟩ := set_pair k s w 0 a b
  obtain ⟨_,_,_,e,_,d,r,_⟩ := first k s v
  rw [g,h] at r
  rw [h] at d
  exact ⟨v,p,g,h,e,r,d⟩

theorem compile (f : Input → Bool) :
    ∃ k : Key,∀ s : Input,∃ m : Mask,∃ b : Bool,∀ w : Digits,
      let x := turn k s w 0
      let y := turn k s w 1
      let z := turn k s w 2
      x 1=f s ∧ twoLink x ∧ y 1=applyGate m (f s) (w 0) (w 1) ∧ y 3=f s ∧
        localUse y= !f s ∧ reuse y=(f s || (w 0 ^^ b)) ∧
        run (install k s w) 52 2=(y 1 ^^ (f s || y 2)) ∧
        z 1=(y (-1) ^^ ((f s || y 2) && (y 1 ^^ !y 0))) := by
  let k : Key := truthIndex f
  refine ⟨k,fun s => ?_⟩
  let u : Digits := fun _ => false
  obtain ⟨m,b,r⟩ := joint k s u 0
  refine ⟨m,b,fun w => ?_⟩
  obtain ⟨a,h,_,c,d,_,e,g⟩ := first k s w
  obtain ⟨p,_,q,_⟩ := r w (by intro i l;omega)
  have l : left (turn k s u 0)=false := (ready k s u).2.2.1
  have t : value k s=f s := Logic.packed f s
  rw [a] at p
  rw [a,l,Bool.xor_false] at q
  rw [←t]
  exact ⟨a,h,p,c,d,q,e,g⟩

end Rule30.Grid.Feedback
