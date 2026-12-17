import Rule30.GridFeedbackCheck

/-!
One literal control is used in two mutually exclusive ways.
Flipping it at installation reverses either the new register
or the enable bit of the following write. Which changes is
decided by the old generated value. Site 2 on the next tick
always reports a change. The same experiment works twice in
the same program.
-/
namespace Rule30.Grid.Feedback.Chain
open Logic (Ternary)
open Wire (Digits)

def changed (h : Five) (i : Fin 5) : Five := ⟨(h.val ^^^ (2^i.val))%32,by omega⟩

theorem flipped : ∀ h : Five,∀ i j : Fin 5,
    bit (changed h i) j.val=(bit h j.val ^^ decide (j.val=i.val)) := by decide +kernel

theorem wire (g : Ternary) (h : Five) (w : Digits) (i : Fin 5) :
    stream g (changed h i) w=Wire.Head.flip (stream g h w) (21+i.val) := by
  funext j
  by_cases p : j<21
  · simp only [Wire.Head.flip,if_neg (show j≠21+i.val by omega),stream,if_pos p]
  by_cases q : j<26
  · let t : Fin 5 := ⟨j-21,by omega⟩
    have f : (changed h i).val.testBit (j-21)=
        (h.val.testBit (j-21) ^^ decide (j-21=i.val)) := flipped h i t
    by_cases e : j=21+i.val
    · rw [Wire.Head.flip,if_pos e,←e,stream,stream,if_neg p,if_pos q,
        if_neg p,if_pos q,f,decide_eq_true (show j-21=i.val by omega)]
      exact (show ∀ a b : Bool,(a ^^ true ^^ b)= !(a ^^ b) by decide) _ _
    simp only [Wire.Head.flip,if_neg e,stream,if_neg p,if_pos q,f,
      decide_eq_false (show j-21≠i.val by omega),Bool.xor_false]
  simp only [Wire.Head.flip,if_neg (show j≠21+i.val by omega),stream,if_neg p,if_neg q]

def Dispatch (c : Bool) (x y : Row) : Prop :=
  x 3=c ∧ y 3=c ∧ x 2≠y 2 ∧
  (x 1 ^^ y 1)=c ∧ (reuse x ^^ reuse y)= !c ∧ step x 2≠step y 2

theorem combine {c : Bool} {x y : Row} (a : x 3=c) (b : x 3=y 3) (d : x 2≠y 2)
    (e : (x 1 ^^ y 1)=c) : Dispatch c x y := by
  have f := b.symm.trans a
  have r : (Logic.awake x ^^ Logic.awake y)= !c := by
    rw [Logic.awake,Logic.awake,a,f]
    exact (show ∀ p q c : Bool,p≠q → ((p || c) ^^ (q || c))= !c by decide) _ _ _ d
  refine ⟨a,f,d,e,by rw [reuse_test,reuse_test,r],?_⟩
  change (x 1 ^^ Logic.awake x)≠(y 1 ^^ Logic.awake y)
  exact (show ∀ p q a b c : Bool,(p ^^ q)=c → (a ^^ b)= !c →
    (p ^^ a)≠(q ^^ b) by decide) _ _ _ _ _ e r

theorem first_change (g : Ternary) (h : Five) (w : Digits) :
    Dispatch (bit h 0) (run (row g h w) 73) (run (row g (changed h 1) w) 73) := by
  have u := (first_digit (header g) 0 (stream g h w) 11).2
  rw [show 2*11=21+(1:Fin 5).val by decide,←wire] at u
  refine combine (first_write g h w).2.2 u.1 u.2.1 ?_
  rw [(first_write g h w).1,(first_write g (changed h 1) w).1]
  exact (show ∀ a : Five,(firstValue a ^^ firstValue (changed a 1))=bit a 0 by decide) _

theorem second_change (g : Ternary) (h : Five) (w : Digits) :
    Dispatch (firstValue h) (run (row g h w) 75) (run (row g (changed h 3) w) 75) := by
  have u := (first_digit (header g) 0 (stream g h w) 12).2
  rw [show 2*12=21+(3:Fin 5).val by decide,←wire] at u
  refine combine (second_write g h w).2 u.1 u.2.1 ?_
  rw [(second_write g h w).1,(second_write g (changed h 3) w).1]
  have e : ∀ a : Five,triple (changed a 3)=triple a ∧ firstValue (changed a 3)=firstValue a ∧
      bit (changed a 3) 3= !bit a 3 ∧ bit (changed a 3) 4=bit a 4 := by decide
  obtain ⟨a,b,c,d⟩ := e h
  rw [lastValue,lastValue,a,b,c,d]
  exact (show ∀ x y z t : Bool,
    ((x ^^ (y && z) ^^ t) ^^ (x ^^ (y && !z) ^^ t))=y by decide) _ _ _ _

end Rule30.Grid.Feedback.Chain
