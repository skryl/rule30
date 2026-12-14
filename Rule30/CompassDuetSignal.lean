import Rule30.CompassDuetValues

/-!
Both headers see the same two operands at the initial address.
The raw cell is their XOR in one header and the second operand in
the other. On the paired inputs the two decisions are opposite.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet.Panel
open Radix (Program)
open Gray (gray index)
variable (q : Panel)

theorem function {n : Nat} (h : 0=index n) :
    q.raw (q.row n)=
      if q.mode then (gray n).testBit 1 else ((gray n).testBit 0 ^^ (gray n).testBit 1) := by
  cases u : q.mode
  · rw [q.fast u,(q.decision h).1,Sweep.mismatch,Gray.state,Gray.separated,Gray.separated];rfl
  rw [q.slow u,q.operand h,Gray.state,Gray.separated];rfl

theorem signal (p : Program) (x : Nat) :
    q.raw (q.row (entry p (2*x)))=
      (!q.mode && !(upper p x).testBit 0) := by
  have v := low p x (d:=0) (by decide)
  change (entry p (2*x)).testBit 0=_ ∧ (gray (entry p (2*x))).testBit 1=false ∧
    (gray (entry p (2*x))).testBit 0=_ at v
  rw [q.function (starting p x),v.2.1,v.2.2]
  cases q.mode <;> simp

theorem reads {p : Program} {x : Nat} (h : (upper p x).testBit 0=false) :
    q.raw (q.row (entry p (2*x)))=(!q.mode) ∧
      q.raw (q.row (entry p (2*x+2)))=false := by
  rw [q.signal,show 2*x+2=2*(x+1) by omega,q.signal,reverse,h]
  simp


theorem firstInterval (p : Program) (x : Nat) :
    q.span (entry p (2*x)) (entry p (2*x+1))=q.last 0 := by
  rw [(immediate p x).2,←Radix.finish (starting p x)]
  exact q.outside (starting p x)

theorem threeIntervals (p : Program) (x : Nat) :
    q.span (entry p (2*x)) (entry p (2*x+3))=
      q.last 0+q.span (entry p (2*x+1)) (entry p (2*x+2))+q.last 0 := by
  have e := q.firstInterval p (x+1)
  rw [show 2*(x+1)=2*x+2 by omega] at e
  have f := q.firstInterval p x
  have g (j : Nat) : Chime.phase (entry p j)<Chime.phase (entry p (j+1)) :=
    Radix.Panel.future (Radix.step (w:=2) (by decide) _ _)
  have u := g (2*x)
  have v := g (2*x+1)
  have z := g (2*x+2)
  conv => rhs;lhs;lhs;rw [←f]
  conv => rhs;rhs;rw [←e]
  simp only [Radix.Panel.span,←Nat.mul_add]
  apply congrArg (q.P*·)
  simp only [show 2*x+1+1=2*x+2 by omega,show 2*x+2+1=2*x+3 by omega] at v z ⊢
  omega

end Rule30.Rotor.Front.Pair.Compass.Duet.Panel
