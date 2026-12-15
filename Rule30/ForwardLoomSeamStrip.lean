import Rule30.PacketSpatial

/-! An exact periodic strip beside a fixed head. Only two
sample intervals of width are needed. Its agreement forces
progressively more agreement to the west on earlier rows. -/
namespace Rule30.ForwardLoom.Strip
open Diagonal.Packets

def Band (x y : Row) (a : Int) (d : Nat) :=
  ∀i,a≤i → i<a+2*↑d → x i=y i

def Repeated (x y : Row) (a : Int) (d n : Nat) :=
  ∀j≤n,Band (run x (j*d)) (run y (j*d)) a d

variable {x y : Row} {a : Int} {d n : Nat}

theorem Repeated.start (h : Repeated x y a d n) : Band x y a d :=
  by simpa [run] using h 0 (by omega)

theorem Repeated.later (h : Repeated x y a d (n+1)) :
    Repeated (run x d) (run y d) a d n := by
  intro j l
  have u := h (j+1) (by omega)
  rw [Nat.succ_mul,Nat.add_comm,run_add,run_add _ d] at u
  exact u

theorem shiftLeft (h : Band x y a d)
    (h' : ∀i,a-↑(n*d)≤i → i<a+2*↑d → run x d i=run y d i) :
    ∀i,a-↑((n+1)*d)≤i → i<a+2*↑d → x i=y i := by
  suffices p : ∀k≤(n+1)*d,∀i,a-↑k≤i → i<a+2*↑d → x i=y i from p _ (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro _ i e l
    exact h i (by omega) l
  | succ k ih =>
    intro l i e r
    by_cases z : a-↑k≤i
    · exact ih (by omega) i z r
    refine Spatial.cancel (t:=d) (i:=i) (j:=i) ?_ ?_
    · intro m m₀ m₁
      exact ih (by omega) _ (by omega) (by omega)
    rw [Nat.succ_mul] at l
    exact h' _ (by omega) (by omega)

theorem Repeated.force (h : Repeated x y a d n) :
    ∀i,a-↑(n*d)≤i → i<a+2*↑d → x i=y i := by
  induction n generalizing x y with
  | zero =>
    intro i e l
    exact h.start i (by simp at e;exact e) l
  | succ n ih =>
    exact shiftLeft h.start (ih h.later)

theorem Repeated.now (h : Repeated x y a d n) (g : 0<d) (t : Nat) (e : t≤n*d)
    (i : Int) (l : a-↑(n*d)+↑t≤i) (r : i≤a+↑d) :
    run x t i=run y t i := by
  induction n generalizing x y t with
  | zero =>
    have q : t=0 := by simpa using e
    rw [q,run,run]
    exact h.force _ (by omega) (by omega)
  | succ n ih =>
    by_cases f : t<d
    · have s := h.force
      have q : Ground.right x t (i-t)=Ground.right y t (i-t) := by
        apply Spatial.cone
        intro k v
        exact s _ (by omega) (by omega)
      simpa [Ground.right] using q
    rw [Nat.succ_mul] at e l
    rw [show t=d+(t-d) by omega,run_add,run_add _ d]
    exact ih h.later (t-d) (by omega) (by omega)

end Rule30.ForwardLoom.Strip
