import Rule30.TwoCompare
import Rule30.EncodingAdvance

/-!
One finite binary input encoding. The row at tick zero is the
initial X test. No separate start signal or setup time is needed.
-/
namespace Rule30.Two.Compare
open Double
open Double.Mask (Table)

def input (m : Table) (x y : Nat) := Double.input m ⟨0,x,y⟩

def before := Compiler.encoding stored fun w =>
  let p := Double.parse w
  (p.1,Mask.prev p.1 (State.pulse p.2.b p.2.c))

def encoding := before.advance 57

variable (m : Table) (x y : Nat)

theorem start : encoding.row (input m x y)=row m ⟨.x,x,y⟩ := by
  rw [encoding,Encoding.advance_row,before,Compiler.encoded,input,Double.parse_input]
  change run (Stored.warm m (State.pulse x y)) 57=phase m x y (-7)
  rw [← phase_warm,phase_after]
  rfl

theorem valid : (simulation m).Rel ⟨.x,x,y⟩ (encoding.row (input m x y)) :=
  ⟨trivial,start ..⟩

theorem alarm :
    Halts (step program) (stopped program) ⟨.x,x,y⟩ ↔
      both.eventually (encoding.row (input m x y)) := (simulation m).correct (valid ..)

theorem exactly (t : Nat) :
    both.fires (run (encoding.row (input m x y)) t) ↔ t=7+2048*x ∧ x=y := by
  rw [start,exact_time]

/-- The report at tick 7, before any further comparison, restores
the ordinary two-register encoding for every input. -/
theorem launch : run (encoding.row (input m x y)) 7=install m (State.pulse x y) := by
  rw [start]
  change run (phase m x y (-7)) 7=_
  rw [phase_after,show (-7:Int)+↑(7:Nat)=0 by rfl,phase_zero]

theorem distinct {m v : Table} {x y u w : Nat}
    (h : encoding.row (input m x y)=encoding.row (input v u w)) :
    m=v ∧ x=u ∧ y=w := by
  have e := launch m x y
  rw [h,launch] at e
  obtain ⟨r,g⟩ := Stored.injective e.symm
  simp only [State.pulse,State.mk.injEq] at g
  exact ⟨r,by omega,by omega⟩

end Rule30.Two.Compare
