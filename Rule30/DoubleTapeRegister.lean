import Rule30.DoubleTapeWrite

/-!
A reusable two-counter interface. The stationary counter is the
distance to a right-moving marker. A second marker approaches a moving
command ray. The command receives a zero-dependent write.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

def leftCell (a : Nat) : Int := 200+202*a
def rightCell (o : Int) (b : Nat) := o+1684+1818*b

/-- Its left endpoint is stationary. The first marker bit is at 200+202a. -/
def Bank (x : Row) (a : Nat) := Lane .right x 0 (197+202*a)

structure Registers (x : Row) (o : Int) (a b : Nat) : Prop where
  left : Bank x a
  right : Incoming x o b
  apart : 202*a+202 < o

variable {x y : Row} {o : Int} {a b d : Nat}

theorem Bank.grow (h : Bank x a) (i : Nat) : Bank (run x (2020*i)) (a+i) := by
  have lane := (Lane.right h (202*i)).1
  rw [show 10*(202*i)=2020*i by omega] at lane
  have upper : 197+202*(a:Int)-9*↑(202*i:Nat)+↑(2020*i:Nat) =
      197+202*↑(a+i:Nat) := by omega
  refine ⟨?_,⟨?_,⟨0,by decide,fun r hr => False.elim (Nat.not_lt_zero r hr)⟩⟩,?_⟩
  · unfold Aligned
    rw [show Form.right.phase=90 by rfl]
    omega
  · intro r hr
    have e := lane.2.1.1 r hr
    rw [frame,show 197+202*(a:Int)-9*↑(202*i:Nat)+r+↑(2020*i:Nat)=
      197+202*↑(a+i:Nat)+r by omega] at e
    exact e
  intro j hj
  have e := lane.early (j-↑(2020*i:Nat)) (by omega)
  rw [frame,Int.sub_add_cancel,stock,bit.same (j:=95+j) (by omega)] at e
  rw [e,stock,Bool.false_and,Bool.xor_false]
  simp

theorem Bank.gap (h : Bank x a) :
    (∀ j<leftCell a, x j=stock 0 j) ∧ x (leftCell a)=false := by
  constructor
  · intro j hj
    by_cases lo : j<197+202*(a:Int)
    · exact Lane.early h j lo
    obtain ⟨i,e,lt⟩ : ∃ i : Nat, j=197+202*a+i ∧ i<3 :=
      ⟨(j-197-202*a).toNat,by omega,by unfold leftCell at hj;omega⟩
    rw [e,h.2.1.1 _ (by change i<5;omega),stock,bit.same (j:=90+i) (by omega)]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> decide
  rw [show leftCell a=197+202*(a:Int)+↑(3:Nat) by unfold leftCell;omega,
    h.2.1.1 3 (by decide)]
  decide

theorem Bank.test (h : Bank x a) : x 200=decide (a≠0) := by
  by_cases z : a=0
  · subst a
    exact h.gap.2
  rw [h.gap.1 _ (by unfold leftCell;omega),decide_eq_true z]
  decide

theorem Bank.copy (h : Bank x a) (e : ∀ j≤leftCell a+1, y j=x j) : Bank y a := by
  refine ⟨h.1,⟨?_,⟨0,by decide,fun r hr => False.elim (Nat.not_lt_zero r hr)⟩⟩,?_⟩
  · intro i hi
    change i<5 at hi
    rw [e _ (by unfold leftCell;omega)]
    exact h.2.1.1 i hi
  intro j hj
  rw [e _ (by unfold leftCell;omega)]
  exact h.2.2 j hj

theorem Bank.install (h : ∀ j≤leftCell a+1, x j=stock 0 j) :
    Bank (clear x (leftCell a)) a := by
  refine ⟨?_,⟨?_,⟨0,by decide,fun r hr => False.elim (Nat.not_lt_zero r hr)⟩⟩,?_⟩
  · unfold Aligned
    rw [show Form.right.phase=90 by rfl]
    omega
  · intro i hi
    change i<5 at hi
    rw [clear,h _ (by unfold leftCell;omega),stock,bit.same (j:=90+i) (by omega)]
    simp only [show (197:Int)+202*a+i=leftCell a ↔ i=3 by unfold leftCell;omega]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> decide
  intro j hj
  rw [clear,if_neg (by unfold leftCell;omega),h _ (by unfold leftCell;omega),
    Bool.false_and,Bool.xor_false]

theorem Bank.shorten (h : Bank x a) (lt : d<a) :
    x (leftCell d)=true ∧ Bank (clear x (leftCell d)) d := by
  have eq (j : Int) (hj : j≤leftCell d+1) : x j=stock 0 j :=
    h.gap.1 _ (by unfold leftCell at *;omega)
  refine ⟨?_,Bank.install eq⟩
  rw [eq _ (by omega),stock,bit.same (j:=93) (by unfold leftCell;omega)]
  decide

theorem Incoming.copy (h : Incoming x o b)
    (e : ∀ j≥o-1, y j=x j) : Incoming y o b := by
  obtain ⟨z,edge,lane⟩ := h
  refine ⟨z,⟨?_,?_⟩,lane⟩
  · rw [shift,e _ (by omega)]
    exact edge.1
  intro i hi
  rw [shift,e _ (by omega)]
  exact edge.2 _ hi

theorem Registers.transfer (h : Registers x o a b) (i : Nat) (hi : i≤b) :
    Registers (run x (2020*i)) (o+2020*i) (a+i) (b-i) :=
  ⟨h.left.grow i,h.right.step i hi,by have := h.apart;omega⟩

/-- A write at the present checkpoint, leaving every cell but the new
endpoint alone. The unchanged counter keeps its ordinary interpretation. -/
theorem Registers.leftWrite (h : Registers x o a b) (lt : d<a) :
    x (leftCell d)=true ∧ Registers (clear x (leftCell d)) o d b := by
  obtain ⟨u,v⟩ := h.left.shorten lt
  have := h.apart
  refine ⟨u,v,h.right.copy ?_,by omega⟩
  intro i hi
  exact if_neg (by unfold leftCell;omega)

theorem Registers.rightWrite (h : Registers x o a b) (lt : d<b) :
    x (rightCell o d)=true ∧ Registers (clear x (rightCell o d)) o a d := by
  obtain ⟨u,v⟩ := h.right.shorten lt
  have := h.apart
  refine ⟨u,h.left.copy ?_,v,h.apart⟩
  intro i hi
  exact if_neg (by unfold leftCell at hi;unfold rightCell;omega)

/-- The growing left region is common even at intermediate ticks.
An arbitrary approaching counter cannot change its growth rule. -/
theorem Bank.isolation (h : Bank x a) (h' : Bank y a) (t : Nat) (j : Int)
    (lo : j≤189+202*(a:Int)+↑(t/10:Nat)) : run x t j=run y t j := by
  have left (z : Row) (p : Bank z a) :
      run z t j=stock (0+t) (j-t) := by
    have v := (Lane.right p (t/10+1)).2 t (by omega) (j-t) (by omega)
    rw [frame,Int.sub_add_cancel] at v
    exact v
  exact (left x h).trans (left y h').symm

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
