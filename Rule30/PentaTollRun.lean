import Rule30.PentaTollSlot

/-! One stationary state at each return, with a launch inside
the turn already announcing the *next* state. -/
namespace Rule30.Penta.Toll
open Rule30.HiddenTile.Holly.Home (period)
open Rule30.Two.Feedback.Five (Held State)
set_option Elab.async false
variable {x : Row} {p : Program} {s : Nat → State} {a b : State} {n : Nat}

theorem Ready.installed (h : Ready x p n a) :
    Held x (circuit (p n) (supply p (n+1))) a :=
  ⟨h.base.trans (Toll.installed p n),h.data⟩

theorem Ready.next (h : Ready x p n a) (g : Carries (p n) a b) :
    Ready (run x period) p (n+1) b :=
  g.round h.installed

theorem Ready.after (h : Ready x p n (s 0)) (g : Runs p n s) (k : Nat) :
    Ready (run x (period*k)) p (n+k) (s k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact ih.next (g k)

def depart (k : Nat) := period*k+10270
def anchor (k : Nat) := period*k+11235
def mark (k : Nat) := period*k+11561

theorem Ready.flight (h : Ready x p n (s 0)) (g : Runs p n s) (k : Nat) :
    Boarding (drift x (depart k) (-4740)) (supply p (n+k+1)) (s (k+1)) := by
  rw [depart,drift,run_add]
  exact Carries.launch (g k) (h.after g k).installed

end Rule30.Penta.Toll
