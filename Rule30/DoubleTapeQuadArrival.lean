import Rule30.DoubleTapeQuadPhase

/-!
A right marker can land at any desired eastward displacement.
Each extra ten ticks uses nine more stock cells. The border
verification is reduced to the last thirteen ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
open Ruler Receiver.Wave.Dispatch Two.Feedback.Five
open Three (body body_fits)
set_option Elab.async false

def time (d : Nat) := 808+10*d
def cells (d : Nat) := 808+9*d
def edge (d : Nat) (q : State) := 798+10*d-q.val
def leadIn (q : State) := 9+11*q.val
def shield (d : Nat) (x : Row) : Row := fun j =>
  if j< -↑(cells d)-2 then stock 0 j else x j

def Arrival (d : Nat) (x : Row) (q : State) :=
  Lane .right (shift (frame (shield d x) (edge d q)) (-↑(cells d))) (394-q.val)
    (-5+↑(leadIn q)) ∧
  Clean (shield d x) 0 (edge d q) (-↑(cells d))

variable {d t n : Nat} {x : Row} {q : State} {b : Int}

theorem high (d : Nat) (x : Row) (t : Nat) (j : Int) (lo : -↑(cells d)-2≤j) :
    frame x t j=frame (shield d x) t j :=
  same (a:=-↑(cells d)-2) (fun _ _ => (if_neg (by omega)).symm) _ j lo

theorem stock_move (d t : Nat) (j : Int) :
    stock (t+404+10*d) (j-↑(cells d))=stock t j := by
  unfold stock cells
  exact bit.same (by omega)

theorem land
    (h : Lane .right x (t+404+10*d) (b-↑(cells d))) :
    Lane .right (shift x (-↑(cells d))) t b := by
  refine ⟨?_,Stride.head ?_,?_⟩
  · have e := h.1
    unfold Aligned cells at *
    omega
  · intro i hi
    rw [shift,show b+↑i+ -↑(cells d)=b-↑(cells d)+↑i by omega]
    exact h.2.1.1 i hi
  intro j hj
  rw [shift,h.early _ (by omega),Bool.false_and,Bool.xor_false,
    ←Int.sub_eq_add_neg,stock_move]

theorem Arrival.ofLane
    (a : Lane .right (frame (shield d x) t) t b)
    (e : Clean (shield d x) 0 t (-↑(cells d)))
    (et : t+10*n=edge d q) (eb : b-9*n= -5+↑(leadIn q)-↑(cells d)) :
    Arrival d x q := by
  obtain ⟨w,c⟩ := a.right n
  rw [←add,et,eb,show edge d q=394-q.val+404+10*d by unfold edge;omega] at w
  have late : Clean (frame (shield d x) t) (0+t) (10*n) (-↑(cells d)) := by
    rw [Nat.zero_add]
    intro u hu j hj
    exact c u hu j (by rw [eb];unfold leadIn;omega)
  have all := e.join late (Int.le_refl _)
  rw [et] at all
  exact ⟨by rw [show edge d q=394-q.val+404+10*d by unfold edge;omega];exact land w,all⟩

theorem Arrival.next (a : Arrival d x q) :
    Mode (Guarded.after x (time d) (cells d)) q := by
  have e := (a.1.right 1).1
  rw [show 394-q.val+10*1=404-q.val by omega,
    show (-5:Int)+↑(leadIn q)-9*↑(1:Nat)= -5+11*q.val by unfold leadIn;omega] at e
  have out := emerge e
  rw [←Ruler.add,move,←Ruler.add,
    show edge d q+(10*1+q.val)=time d by unfold edge time;omega] at out
  apply out.copy
  intro i hi
  rw [Guarded.after,shift,shift,←high _ _ _ _ (by omega)]

private theorem last (r : State) (j : Fin 13) :
    let i := j.val
    let v := body (394-r.val) (leadIn r)
    let n := Quick.clear v (leadIn r+5) i
    let w := evolve v i
    i<10+r.val →
    3<n ∧ w.testBit 3=stock (394-r.val+i) (-2) ∧
    (stock (394-r.val+i) (-2)=true ∨
      (4<n ∧ w.testBit 4=stock (394-r.val+i) (-1))) := by
  decide +revert +kernel

theorem Arrival.border (f : Arrival d x q) (t : Nat) (lt : t<time d) :
    frame x t (-↑(cells d)-2)=stock t (-↑(cells d)-2) ∧
    (frame x t (-↑(cells d)-2) || frame x t (-↑(cells d)-1))=
      (stock t (-↑(cells d)-2) || stock t (-↑(cells d)-1)) := by
  rw [high d x t _ (by omega),high d x t _ (by omega)]
  obtain ⟨a,c⟩ := f
  by_cases early : t<edge d q
  · rw [c _ early _ (by omega),c _ early _ (by omega),Nat.zero_add]
    exact ⟨rfl,rfl⟩
  let i := t-edge d q
  have same : edge d q+i=t := by unfold i;omega
  have shifted : 394-q.val+i+404+10*d=t := by unfold edge at same;omega
  have small : i<10+q.val := by unfold edge time at *;omega
  obtain ⟨lo,u,v⟩ := last q ⟨i,by omega⟩ small
  have h := Quick.reveal (body_fits a) i
  have m (k : Int) : stock (394-q.val+i) (-k)=stock t (-↑(cells d)-k) := by
    rw [←stock_move d,shifted,show -k-↑(cells d)= -↑(cells d)-k by omega]
  rw [move,←Ruler.add,same] at h
  change (evolve (body (394-q.val) (leadIn q)) i).testBit 3=stock (394-q.val+i) (-2) at u
  have low := (h 3 lo).trans (u.trans (m 2))
  rw [shift,show (-5:Int)+↑(3:Nat)+ -↑(cells d)= -↑(cells d)-2 by omega] at low
  rw [low]
  refine ⟨rfl,?_⟩
  rcases v with b|⟨hi,b⟩
  · have z : stock t (-↑(cells d)-2)=true := (m 2).symm.trans b
    rw [z,Bool.true_or,Bool.true_or]
  have r := (h 4 hi).trans (b.trans (m 1))
  rw [shift,show (-5:Int)+↑(4:Nat)+ -↑(cells d)= -↑(cells d)-1 by omega] at r
  rw [r]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
