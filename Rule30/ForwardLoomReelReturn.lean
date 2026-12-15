import Rule30.ForwardLoomReelInverse
import Rule30.ForwardLoomReelDetector

/-! A collision cannot write a new value and restore the full queue
format. At a complete clock return the entire earlier row, including
the value of the chosen payload, is forced by the later one. -/
namespace Rule30.ForwardLoom.Reel

variable {f : Labels} {x : Row} {k : Nat}

theorem move_view (f : Labels) (k : Nat) : move (view f k) k=f := by
  funext j
  rw [move,view,show 17*↑k+(j-17*↑k)=j by omega]

theorem reenter : run x (period*k)=row f ↔ x=row (view f k) := by
  have q : run (row (view f k)) (period*k)=row f := by rw [conveyor,move_view]
  exact ⟨fun e => unique (e.trans q.symm),fun e => by rw [e,q]⟩

theorem noWrite (h : run x (period*k)=row f) (i : Int) :
    run x (period*k) i=x (i-port k) := by
  rw [reenter.mp h,portShift]

theorem priorLabel (h : run x (period*k)=row f) (j : Int) :
    f j=x (26*j-port k) := by
  rw [←noWrite h,h,literal]

theorem requiresEdit {g : Labels} {y : Row}
    (h : run x (period*k)=row f) (u : run y (period*k)=row g)
    (j : Int) (e : x (26*j-port k)=y (26*j-port k)) : f j=g j := by
  rw [priorLabel h,priorLabel u,e]

end Rule30.ForwardLoom.Reel
