import Rule30.DoubleTapeThreeTurn

/-!
The lane returns to the same station after 404 ticks. The inversion
boundary for the next command needs exactly one raw bit and the OR
of two adjacent bits. The last step can hide a discrepancy in the
second bit, so agreement of both raw cells is not assumed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
open Ruler Receiver.Wave.Dispatch
set_option Elab.async false

variable {x : Row} {k : Key} {q : State}

private theorem move_lane {t : Nat} {b : Int} (h : Lane .right x t (b+-404)) :
    Lane .right (shift x (-404)) t b := by
  refine ⟨?_,Stride.head ?_,?_⟩
  · have a := h.1
    unfold Aligned at *
    omega
  · intro i hi
    rw [shift,show b+↑i+ -404=b+ -404+↑i by omega]
    exact h.2.1.1 i hi
  intro i hi
  rw [shift,h.early _ (by omega),Bool.false_and,Bool.xor_false]
  unfold stock
  apply bit.same
  omega

def edge (q : State) : Nat := 394-q.val
def leadIn (q : State) : Nat := 9+11*q.val

theorem Drive.arrive (d : Drive x k) (h : Mode x q) :
    let r := next k q
    Lane .right (shift (frame (shield x) (edge r)) (-404))
      (edge r) (-5+↑(leadIn r)) ∧ Clean (shield x) 0 (edge r) (-404) := by
  obtain ⟨a,e⟩ := d.first h
  obtain ⟨w,c⟩ := a.right (rounds k q-1)
  obtain ⟨_,_,et,eb⟩ := params k q
  rw [←add,et,eb] at w
  have late : Clean (frame (shield x) (lag k q)) (0+lag k q)
      (10*(rounds k q-1)) (-404) := by
    rw [Nat.zero_add]
    intro u hu j hj
    exact c u hu j (by rw [eb];omega)
  have all := e.join late (Int.le_refl _)
  rw [et] at all
  refine ⟨move_lane ?_,all⟩
  rw [show (-5:Int)+↑(leadIn (next k q))+ -404= -400+11*(next k q).val by unfold leadIn;omega]
  exact w

theorem Drive.next (d : Drive x k) (h : Mode x q) :
    Mode (run x 404) (Three.next k q) := by
  let r := Three.next k q
  have e := ((d.arrive h).1.right 1).1
  rw [show edge (Three.next k q)+10*1=404-r.val by unfold edge r;omega,
    show (-5:Int)+↑(leadIn (Three.next k q))-9*↑(1:Nat)= -5+11*r.val by
      unfold leadIn r;omega] at e
  have out := emerge (q:=r) e
  rw [←Ruler.add,move,←Ruler.add,
    show edge (Three.next k q)+(10*1+r.val)=404 by unfold edge r;omega] at out
  apply out.copy
  intro i hi
  rw [shift,←shield.high _ _ _ (by omega),frame,show i+ -404+↑(404:Nat)=i by omega]

private theorem last (r : State) (j : Fin 12) :
    let i := j.val
    let v := body (edge r) (leadIn r)
    let n := Quick.clear v (leadIn r+5) i
    let w := evolve v i
    i<10+r.val →
    3<n ∧ w.testBit 3=stock (edge r+i) (-406) ∧
    (stock (edge r+i) (-406)=true ∨
      (4<n ∧ w.testBit 4=stock (edge r+i) (-405))) := by
  decide +revert +kernel

theorem Drive.border (d : Drive x k) (h : Mode x q) (t : Nat) (lt : t<404) :
    frame x t (-406)=stock t (-406) ∧
    (frame x t (-406) || frame x t (-405))=(stock t (-406) || stock t (-405)) := by
  rw [shield.high _ _ _ (by decide),shield.high _ _ (-405) (by decide)]
  obtain ⟨a,c⟩ := d.arrive h
  let r := Three.next k q
  by_cases early : t<edge r
  · rw [c _ early _ (by decide),c _ early (-405) (by decide),Nat.zero_add]
    exact ⟨rfl,rfl⟩
  let i := t-edge r
  have same : edge r+i=t := by unfold i;omega
  have small : i<10+r.val := by unfold i edge;omega
  obtain ⟨lo,u,v⟩ := last r ⟨i,by omega⟩ small
  change Lane .right (shift (frame (shield x) (edge r)) (-404)) (edge r) _ at a
  have f := Quick.reveal (body_fits a) i
  rw [move,←Ruler.add,same] at f
  change (evolve (body (edge r) (leadIn r)) i).testBit 3=stock (edge r+i) (-406) at u
  rw [same] at u
  have low : frame (shield x) t (-406)=stock t (-406) := (f 3 lo).trans u
  rw [low]
  refine ⟨rfl,?_⟩
  rcases v with b|⟨hi,b⟩
  · change stock (edge r+i) (-406)=true at b
    rw [same] at b
    rw [b,Bool.true_or,Bool.true_or]
  change (evolve (body (edge r) (leadIn r)) i).testBit 4=stock (edge r+i) (-405) at b
  rw [same] at b
  have high : frame (shield x) t (-405)=stock t (-405) := (f 4 hi).trans b
  rw [high]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
