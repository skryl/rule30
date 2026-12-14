import Rule30.WatchHeadCarry

/-!
Two copies of an extreme left-going signal. A blocking 1 can
remove *both* copies if the site immediately below it has the
appropriate parity. The remaining lower data are unrestricted.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Pulse
open Ruler (frame origin add)
open HeadContact (Clear)

variable {x y : Row} {j d w : Int} {t k : Nat}

theorem update (x : Row) (t : Nat) (j : Int) :
    frame x (t+1) j=(frame x t j ^^ (frame x t (j+1) || frame x t (j+2))) := by
  simp only [frame,run,step,localRule]
  rw [show j+↑(t+1:Nat)-1=j+↑t by omega,
    show j+↑(t+1:Nat)=j+1+↑t by omega,show j+1+↑t+1=j+2+↑t by omega]

theorem cone (h : ∀ i, j≤i → i≤j+2*↑t → x i=y i) : frame x t j=frame y t j :=
  light_cone (fun i a b => h i (by omega) (by omega))

theorem dark (h : ∀ i>j, x i=false) (t : Nat) :
    frame x t j=x j ∧ ∀ i>j, frame x t i=false := by
  induction t with
  | zero => rw [origin];exact ⟨rfl,h⟩
  | succ t ih =>
    constructor
    · rw [update,ih.1,ih.2 _ (by omega),ih.2 _ (by omega)]
      simp
    intro i a
    rw [update,ih.2 _ a,ih.2 _ (by omega),ih.2 _ (by omega)]
    rfl

theorem hold (h : ∀ i, j<i → i≤j+2*↑t → x i=false) : frame x t j=x j := by
  by_cases e : t=0
  · rw [e,origin]
  rw [frame,HeadBoundary.clear (by omega) (fun i a b => h i a (by omega)),
    h (j+2*↑t) (by omega) (by omega)]
  simp

/-- Both rays at the tip of the pulse. The first may initially
contain an arbitrary bit, the second starts at zero. -/
theorem arrive (p : 0<t) (a : j+2*↑t=d) (s : x d=true)
    (h : ∀ i, j<i → i<d → x i=false) :
    frame x t j=(!x j) ∧ frame x t (j+1)=true := by
  constructor
  · rw [frame,HeadBoundary.clear p (fun i l r => h i l (by omega)),a,s]
    simp
  have c : Clear x d (2*t-1) := fun i l r => h i (by omega) r
  have g := c.complement s (by omega)
  rw [HeadContact.write,show (2*t-1+1)/2=t by omega,
    show d-↑(2*t-1:Nat)=j+1 by omega,h _ (by omega) (by omega)] at g
  exact g

private theorem blink (v : y j=true) (h : ∀ i>j, y i=false) (t : Nat) :
    frame y t (j-1)=(y (j-1) ^^ decide (t%2=1)) := by
  induction t with
  | zero => simp [origin]
  | succ t ih =>
    rw [update,Int.sub_add_cancel,(dark h t).1,v,ih]
    by_cases e : t%2=1
    · simp [e,show (t+1)%2≠1 by omega]
    simp [e,show (t+1)%2=1 by omega]

/-- A matched pair blocks both extreme paths at once. The real
row has a pulse at d. The comparison row is blank at and beyond d.
The gate compares them after k ticks through ray w+1. -/
theorem mask (p : 0<t) (b : t<k) (a : j+2*↑t=d) (u : w+2*↑k=d)
    (s : x d=true) (same : ∀ i<d, x i=y i)
    (v : y j=true) (c : y (j-1)=decide (t%2=0)) (h : ∀ i>j, y i=false) :
    ∀ i≤w+1, frame x k i=frame y k i := by
  have aq : ∀ i, j<i → i<d → x i=false := fun i l r => (same i r).trans (h i l)
  obtain ⟨f,g⟩ := arrive p a s aq
  rw [same j (by omega),v] at f
  have eq : ∀ i<j, frame x t i=frame y t i :=
    fun i li => cone (fun i' _ ri => same i' (by omega))
  have near : frame y t (j-1)=true := by
    rw [blink v h,c]
    by_cases l : t%2=0
    · simp [l]
    simp [show t%2=1 by omega]
  have active := (dark h t).1.trans v
  have m : ∀ i<j, frame x (t+1) i=frame y (t+1) i := by
    intro i li
    rw [update,update,eq i li]
    by_cases q : i=j-1
    · rw [q,Int.sub_add_cancel,show j-1+2=j+1 by omega,f,g,active]
      simp
    rw [eq (i+1) (by omega)]
    by_cases r : i=j-2
    · rw [r,show j-2+1=j-1 by omega,near]
      simp
    rw [eq (i+2) (by omega)]
  intro i hi
  rw [show k=t+1+(k-(t+1)) by omega,add x (t+1),add y (t+1)]
  exact cone (j:=i) (t:=k-(t+1)) (fun i' _ ri => m i' (by omega))

end Rule30.Rotor.Front.Pair.Compass.Pulse
