import Rule30.LampRelayRoute

/-!
The six positive cells plus sites −4 through 0 identify the selected
station at every eight-tick boundary. Earlier, this pattern would
force a forbidden trace at site zero. It never occurs in the 21-tick
changeover either.
-/
namespace Rule30.Quick.LampRelay

set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000

def view (p : Bool) (u : Row) : Row := fun i => u (↑(station p)+i)

def guard (p : Bool) (u : Row) : Prop :=
  ∀ i : Int, -4≤i → i≤6 → u i=wall 0 (↑(station p)-i:Int).toNat

theorem limits (p : Bool) : 6≤station p ∧ station p≤13 := by cases p <;> decide

theorem shift (p : Bool) (u : Row) (t : Nat) : view p (run u t)=run (view p u) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,←ih]
    funext i
    simp only [view,step,←Int.add_assoc,←Int.add_sub_assoc]

variable {p q : Bool} {u : Row} {x : Nat}

theorem watch (h : view p u=row x) : guard p u := by
  intro i _ l
  have a := limits p
  have b := congrFun h (i-↑(station p))
  rw [view,show ↑(station p)+(i-↑(station p))=i by omega,row,
    left _ _ (by omega),show -(i-↑(station p))=↑(station p)-i by omega] at b
  exact b

theorem unique (h : view p u=row x) (a : Ready x) (t : Nat)
    (e : guard q (run u t)) : q=p := by
  have b := a.phase (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega,←h,←shift] at b
  have c : ∀ v w : Bool, ∀ d : Fin 8,
      (∀ i : Fin 11, wall d.val (station v+4-i.val)=wall 0 (station w+4-i.val)) → w=v :=
    by decide +kernel
  apply c p q ⟨t%8,by omega⟩
  intro i
  have a₁ := limits p
  have a₂ := limits q
  let j : Int := ↑i.val-4
  have l := congrFun b (j-↑(station p))
  rw [view,show ↑(station p)+(j-↑(station p))=j by omega,
    e j (by unfold j;omega) (by unfold j;omega),left _ _ (by unfold j;omega),
    show (↑(station q)-j:Int).toNat=station q+4-i.val by unfold j;omega,
    show (-(j-↑(station p)):Int).toNat=station p+4-i.val by unfold j;omega] at l
  exact l.symm

private theorem cone (u v : Row) (t : Nat) (i : Int)
    (h : ∀ j : Int, i-↑t≤j → j≤i+↑t → u j=v j) : run u t i=run v t i := by
  induction t generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ t ih =>
    rw [run,run,step,step,ih (i-1) (by intros;apply h <;> omega),
      ih i (by intros;apply h <;> omega),ih (i+1) (by intros;apply h <;> omega)]

theorem forces (h : guard p u) (t : Nat) (l : t≤4) : run u t 0=wall t (station p) := by
  let v : Row := fun j => row 0 (j-↑(station p))
  have a : view p v=row 0 := by funext i;simp only [view,v,show (↑(station p):Int)+i-↑(station p)=i by omega]
  have b := watch a
  rw [cone u v t 0 (by
    intro i hi hj
    exact (h i (by omega) (by omega)).trans (b i (by omega) (by omega)).symm)]
  have r := congrFun (shift p v t) (-↑(station p))
  have z : Ready 0 := by decide
  rw [view,show (↑(station p):Int)+ -↑(station p)=0 by omega,
    a,z.partial _ (by omega),left _ _ (by omega),show (- -↑(station p):Int).toNat=station p
      by omega] at r
  exact r

theorem six (h : guard p (Decade.packed r x)) : FrontSix p x := by
  intro i
  have b := h (1+↑i.val) (by omega) (by omega)
  have k := limits p
  rw [Decade.east,show (↑(station p)-(1+↑i.val):Int).toNat=station p-1-i.val by omega] at b
  exact b

theorem incoming {d : Nat} (e : d%7=0)
    (a : ∀ t<d, run u t 0=decide (t%7≠6))
    (b : run u (d+2) 0=false) (t : Nat) (l : t<d) (p : Bool) : ¬guard p (run u t) := by
  intro h
  have f (i : Nat) (hi : i≤4) : run u (t+i) 0=wall i (station p) :=
    by rw [run_add];exact forces h i hi
  have y := f 0 (by decide)
  rw [Nat.add_zero,a t l,show wall 0 (station p)=true by cases p <;> decide] at y
  simp only [decide_eq_true_eq] at y
  by_cases m : t+2<d
  · have z := f 1 (by decide)
    have w := f 2 (by decide)
    rw [a _ (by omega),show wall 1 (station p)=false by cases p <;> decide] at z
    rw [a _ m,show wall 2 (station p)=false by cases p <;> decide] at w
    simp only [decide_eq_false_iff_not] at z w
    omega
  have z := f 4 (by decide)
  rw [show t+4=d+2 by omega,b,show wall 4 (station p)=true by cases p <;> decide] at z
  contradiction

end Rule30.Quick.LampRelay
