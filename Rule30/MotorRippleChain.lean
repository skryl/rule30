import Rule30.MotorRippleEdit

/-! Chain any number of steps. One diagnostic on the high reference
row can take place at any tick. Its modified future has all subsequent
low visits while keeping the reference row below the moving bit. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple

def Track (y : Row) (d : Int) (n : Nat) :=
  ∀ k≤n, Guard (run y (10*k)) (d+↑k)

variable {x y : Row} {d : Int} {i j n : Nat}

theorem Lead.follows (l : Lead y x d) (h : Track y d n) :
    Lead (run y (10*n)) (run x (10*n)) (d+↑n) := by
  induction n with
  | zero => simpa [run] using l
  | succ n ih =>
    have a := (ih (fun k le => h k (by omega))).next (h n (by omega))
    rwa [←run_add,←run_add,←Nat.mul_succ,
      show d+↑n+1=d+↑(n+1:Nat) by omega] at a

def instant (i : Nat) (t : Fin 10) := 10*i+t.val

def change (y : Row) (d : Int) (i : Nat) (t : Fin 10) :=
  Loop.flipAt true (d+↑i+tap t) (run y (instant i t))

theorem Track.after_edit (h : Track y d n) (lt : i<j) (le : j≤n) (t : Fin 10) :
    Lead (run y (10*j)) (run (change y d i t) (10*j-instant i t)) (d+↑j) := by
  have early : Track (run (run y (10*i)) 10) (d+↑i+1) (j-i-1) := by
    intro k hk
    rw [←run_add,←run_add,←Nat.add_assoc,show 10*i+10+10*k=10*(i+1+k) by omega,
      show d+↑i+1+↑k=d+↑(i+1+k:Nat) by omega]
    exact h _ (by omega)
  have b := ((h i (by omega)).edit t).follows early
  rw [←run_add,←run_add,←Nat.add_assoc,show 10*i+10+10*(j-i-1)=10*j by omega,
    back,altered,←run_add,←run_add,show 10*i+t.val=instant i t by rfl,
    show 10-t.val+10*(j-i-1)=10*j-instant i t by unfold instant;omega,
    show d+↑i+1+↑(j-i-1:Nat)=d+↑j by omega] at b
  exact b

theorem Track.effects (h : Track y d n) (lt : i<j) (le : j≤n) (t : Fin 10) :
    let z := run (change y d i t) (10*j-instant i t)
    visit (run y (10*j)) (d+↑j) true ∧ visit z (d+↑j) false ∧
    run y (10*j) (d+↑j)=true ∧ z (d+↑j)=false := by
  have l := h.after_edit lt le t
  have g := h j le
  exact ⟨g.visit,l.visit g,g.high,l.2.1⟩

end Rule30.Quick.Seven.Library.Steer.Motor.Landing.Counter.Ripple
