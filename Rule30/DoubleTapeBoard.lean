import Rule30.DoubleTapeRegister

/-! Three changes to one periodic background load two independent
unbounded magnitudes and a command bit. No trajectory or report dates
enter this constructor. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

/-- Choose any spacing parameter at least as large as the first input. -/
def dock (w : Nat) : Int := 233+202*w

def armed (w a : Nat) : Row := fun j =>
  if j=dock w-1 then true else clear (stock 0) (leftCell a) j

def board (w a b : Nat) := clear (armed w a) (rightCell (dock w) b)

private theorem offset (w : Nat) (j : Int) : stock 0 (j+dock w)=stock 820 j := by
  rw [stock,stock]
  exact bit.same (by unfold dock;omega)

theorem literal (w a b : Nat) (le : a≤w) (j : Int) :
    board w a b j=(stock 0 j ^^ decide
      (j=leftCell a ∨ j=dock w-1 ∨ j=rightCell (dock w) b)) := by
  have l : leftCell a<dock w-1 := by unfold dock leftCell;omega
  have r : dock w-1<rightCell (dock w) b := by unfold rightCell;omega
  by_cases high : j=rightCell (dock w) b
  · subst j
    have eq : stock 0 (rightCell (dock w) b)=true := by
      rw [stock,bit.same (j:=93) (by unfold rightCell dock;omega)]
      decide
    simp [board,clear,eq]
  by_cases mid : j=dock w-1
  · subst j
    have eq : stock 0 (dock w-1)=false := by
      rw [stock,bit.same (j:=24) (by unfold dock;omega)]
      decide
    simp [board,clear,armed,eq,high]
  by_cases low : j=leftCell a
  · subst j
    have eq : stock 0 (leftCell a)=true := by
      rw [stock,bit.same (j:=93) (by unfold leftCell;omega)]
      decide
    simp [board,clear,armed,eq,high,mid]
  simp [board,clear,armed,low,mid,high]

private theorem mark (b : Nat) :
    Lane .right (clear (stock 820) (1684+1818*b)) 820 (1681+1818*b) := by
  refine ⟨?_,⟨?_,⟨0,by decide,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩⟩,?_⟩
  · unfold Aligned
    rw [show Form.right.phase=90 by rfl]
    omega
  · intro i hi
    change i<5 at hi
    rw [clear,stock,bit.same (j:=90+i) (by omega)]
    simp only [show (1681:Int)+1818*b+i=1684+1818*b ↔ i=3 by omega]
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> decide
  intro j hj
  rw [clear,if_neg (by omega),Bool.false_and,Bool.xor_false]

theorem installed (w a b : Nat) (le : a≤w) :
    Registers (board w a b) (dock w) a b := by
  have l : leftCell a+1<dock w-1 := by unfold leftCell dock;omega
  have r : dock w-1<rightCell (dock w) b := by unfold rightCell;omega
  refine ⟨(Bank.install (x:=stock 0) (a:=a) (fun _ _ => rfl)).copy ?_,
    ⟨_,⟨?_,?_⟩,mark b⟩,by unfold dock;omega⟩
  · intro j hj
    rw [board,clear,if_neg (by omega),armed,if_neg (by omega)]
  · rw [shift,show (-1:Int)+dock w=dock w-1 by omega,board,clear,if_neg (by omega),
      armed,if_pos rfl,clear,if_neg (by omega)]
    decide
  intro j hj
  have high : j+dock w ≠ dock w-1 := by omega
  have far : j+dock w ≠ leftCell a := by omega
  simp only [shift,board,clear,armed,if_neg high,if_neg far,offset,
    show j+dock w=rightCell (dock w) b ↔ j=1684+1818*b by unfold rightCell;omega]

variable {x : Row} {o : Int} {a b : Nat}

/-- Both flags are raw active-low bits. The next command XORs the
second one into an actual cell before the next transfer. -/
theorem Registers.read (h : Registers x o a b) :
    x 200=decide (a≠0) ∧ x (o+1684)=decide (b≠0) ∧
    run x 1870 (o+1869)=true ∧ run x 1870 (o+1870)=false ∧
    run x 1870 (o+1871)=x (o+1684) ∧ run x 1871 (o+1870)=(!x (o+1684)) := by
  have f := h.right.gap.test
  obtain ⟨a₁,a₂,a₃,a₄⟩ := h.right.write
  rw [f,a₁,a₂,a₃,a₄]
  simp [h.left.test]

/-- An independent check of causal control. Clearing the positive
flag is a valid reset to zero and reverses the later write, while all
future left counter values are unchanged. -/
theorem Registers.reset (h : Registers x o a b) (pos : 0<b) :
    let y := clear x (o+1684)
    x (o+1684)=true ∧ Registers y o a 0 ∧
    run x 1871 (o+1870)=false ∧ run y 1871 (o+1870)=true ∧
    ∀ i, Bank (run y (2020*i)) (a+i) := by
  obtain ⟨flag,replaced⟩ := h.rightWrite pos
  rw [show rightCell o 0=o+1684 by unfold rightCell;omega] at flag replaced
  have before := h.right.write
  have after := replaced.right.write
  refine ⟨flag,replaced,?_,after.2.2.2,replaced.left.grow⟩
  exact before.2.2.2.trans (decide_eq_false (by omega))

/-- No read below the common front, even an unbounded history of every
site in that region, distinguishes the two different writes. -/
theorem obstruction (w a : Nat) (le : a≤w) :
    let x := board w a 0
    let y := board w a 1
    let j := dock w+1870
    run x 1871 j=true ∧ run y 1871 j=false ∧
    ∀ (t : Nat) (r : Int), r≤189+202*(a:Int)+↑(t/10:Nat) → run x t r=run y t r := by
  have l := installed w a 0 le
  have r := installed w a 1 le
  exact ⟨l.right.write.2.2.2,r.right.write.2.2.2,l.left.isolation r.left⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
