import Rule30.DoubleTapeGeometricTimer

/-! Two independent geometric magnitudes and a raw operand. Every
positive sample returns the whole interface with (a+1,n-1). The
zero sample enables an increment or decrement of the operand. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
open Ruler

def spacing (w : Nat) : Int := 202*(64*w+1)

def geometric (w a n : Nat) (p u v : Bool) : Row := fun j =>
  if j<spacing w+184 then clear (stock 0) (leftCell (64*a)) j
  else loadCount n p u v (j-spacing w)

structure Couple (x : Row) (o : Int) (a n : Nat) (p u v : Bool) : Prop where
  left : Bank x (64*a)
  right : Timer (shift x o) n p u v
  apart : leftCell (64*a)+1<o+184

variable {x y : Row} {p u v : Bool} {w a m n : Nat} {o : Int}

theorem geometric.ready (w a n : Nat) (p u v : Bool) (le : a≤w) :
    Couple (geometric w a n p u v) (spacing w) a n p u v := by
  have apart : leftCell (64*a)+1<spacing w+184 := by unfold leftCell spacing;omega
  refine ⟨(Bank.install (x:=stock 0) (fun _ _ => rfl)).copy ?_,?_,apart⟩
  · intro j hi
    exact if_pos (by omega)
  have eq : shift (geometric w a n p u v) (spacing w)=
      (fun j => if j<184 then shift (clear (stock 0) (leftCell (64*a))) (spacing w) j
        else loadCount n p u v j) := by
    funext j
    simp only [shift,geometric,Int.add_sub_cancel,
      show j+spacing w<spacing w+184 ↔ j<184 by omega]
  rw [eq]
  exact Timer.load _ _ _ _ _

theorem Couple.run (h : Couple x o a n p u v) (le : m≤n) :
    Couple (Rule30.run x (129280*m)) (o+129280*m) (a+m) (n-m) p u v := by
  have l := h.left.grow (64*m)
  rw [show 2020*(64*m)=129280*m by omega,←Nat.mul_add] at l
  have r := h.right.remaining le
  have eq : frame (shift x o) (129280*m)=shift (Rule30.run x (129280*m)) (o+129280*m) := by
    funext j
    rw [move,shift,frame,shift,
      show j+o+↑(129280*m:Nat)=j+(o+129280*m) by omega]
  rw [eq] at r
  have t := h.apart
  exact ⟨l,r,by unfold leftCell at *;omega⟩

theorem Couple.step (h : Couple x o a (n+1) p u v) :
    Couple (Rule30.run x 129280) (o+129280) (a+1) n p u v ∧
    frame (shift x o) 5911 200=false ∧
    second (frame (shift x o) 5922)=second (frame (shift x o) 24) :=
  ⟨h.run (m:=1) (by omega),h.right.step.2⟩

theorem Couple.sample (h : Couple x o a n p u v) (le : m≤n) :
    let t := 129280*m
    let y := Rule30.run x t
    let z := shift y (o+t)
    let hit := frame z 5911 200
    Couple y (o+t) (a+m) (n-m) p u v ∧
    y 200=decide (a+m≠0) ∧ hit=decide (m=n) ∧
    second (frame z 24)=rawPair u v ∧
    second (frame z 5922)=(rawPair u v+change p hit)%4 := by
  have now := h.run le
  obtain ⟨opening,test,result⟩ := now.right.command
  rw [opening] at result
  refine ⟨now,now.left.test.trans (decide_eq_decide.mpr (by omega)),
    test.trans (decide_eq_decide.mpr (by omega)),opening,result⟩

theorem Timer.copy (h : Timer x n p u v) (e : ∀ j≥184, y j=x j) : Timer y n p u v := by
  refine ⟨h.1.copy (fun _ hj => e _ (by omega)),?_⟩
  intro j lo hi
  exact (e j lo).trans (h.2 j lo hi)

theorem Couple.leftWrite (h : Couple x o a n p u v) (lt : m<a) :
    let j := leftCell (64*m)
    x j=true ∧ Couple (clear x j) o m n p u v := by
  have t := h.apart
  obtain ⟨b,c⟩ := h.left.shorten (d:=64*m) (by omega)
  refine ⟨b,c,h.right.copy ?_,by unfold leftCell at *;omega⟩
  intro j hj
  rw [shift,clear,if_neg (by unfold leftCell at *;omega)]
  rfl

theorem Couple.rightWrite (h : Couple x o a n p u v) (lt : m<n) :
    let j := rightCell 201 (count m)+o
    x j=true ∧ Couple (clear x j) o a m p u v := by
  have t := h.apart
  obtain ⟨b,c⟩ := h.right.shorten lt
  have eq : shift (clear x (rightCell 201 (count m)+o)) o=
      clear (shift x o) (rightCell 201 (count m)) := by
    funext j
    simp only [shift,clear,Int.add_left_inj]
  rw [←eq] at c
  refine ⟨b,h.left.copy ?_,c,t⟩
  intro j hi
  exact if_neg (by unfold rightCell;omega)

/-- Both arbitrary input magnitudes are present on a single row.
The left reading is stationary. The right zero and the signed write
use the common moving frame on every pass through zero. -/
theorem geometric.run (w a n : Nat) (p u v : Bool) (le : a≤w) (m : Nat) (hi : m≤n) :
    let x := geometric w a n p u v
    let t := 129280*m
    let y := Rule30.run x t
    let z := shift y (spacing w+t)
    let hit := frame z 5911 200
    Couple y (spacing w+t) (a+m) (n-m) p u v ∧
    y 200=decide (a+m≠0) ∧ hit=decide (m=n) ∧
    second (frame z 24)=rawPair u v ∧
    second (frame z 5922)=(rawPair u v+change p hit)%4 :=
  (geometric.ready w a n p u v le).sample hi

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
