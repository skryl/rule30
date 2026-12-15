import Rule30.ForwardLoomPostingFlight

/-! A physical half-line follows Rule 30 at every tick. A
comparison run may make any changes outside it, repeatedly.
Ordinary orbits remain the actual computations. -/
namespace Rule30.ForwardLoom.Barrier
open HiddenTile Weave
open Ruler (frame)

def Safe (X : Nat → Row) (B : Int) := ∀ t i,i<B → X (t+1) i=step (X t) i
def moving (X : Nat → Row) (t : Nat) : Row := fun i => X t (i+↑t)

variable {X : Nat → Row} {B : Int}
variable {j : Int} {s : Bool} {bs : List Block} {a : Nat}

theorem ordinary (x : Row) (b : Int) : Safe (run x) b := fun _ _ _ => rfl

theorem Safe.window (h : Safe X B) (a d : Nat) (i : Int) (g : i+↑d≤B) :
    X (a+d) i=run (X a) d i := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,h _ _ (by omega),run,step,step,ih _ (by omega),
      ih _ (by omega),ih _ (by omega)]

theorem Safe.cone (h : Safe X B) (a d : Nat) (i : Int) (g : i+↑a+2*↑d≤B) :
    moving X (a+d) i=frame (moving X a) d i := by
  induction d generalizing i with
  | zero => rw [Nat.add_zero,Ruler.origin]
  | succ d ih =>
    rw [←Nat.add_assoc,moving,h _ _ (by omega),step,advance,
      ←ih _ (by omega),←ih _ (by omega),←ih _ (by omega)]
    unfold moving
    rw [show i+↑(a+d+1:Nat)-1=i+↑(a+d:Nat) by omega,
      show i+↑(a+d+1:Nat)+1=i+2+↑(a+d:Nat) by omega,
      show i+↑(a+d+1:Nat)=i+1+↑(a+d:Nat) by omega]

theorem Safe.strip (h : Safe X B) {d w z : Nat}
    (u : Strip (frame (moving X a) d) j w z) (g : j+↑w+↑a+2*↑d≤B+1) :
    Strip (moving X (a+d)) j w z := by
  intro i l
  rw [h.cone _ _ _ (by omega),u i l]

theorem Safe.heat (h : Safe X B) {d : Nat}
    (u : Hot (frame (moving X a) d) j s bs) (g : j+34+↑a+2*↑d≤B+1) :
    Hot (moving X (a+d)) j s bs := by
  refine ⟨Scale.congruent u.1 ?_,h.strip u.2 (by omega)⟩
  intro i _ l
  exact (h.cone _ _ _ (by omega)).symm

theorem Safe.launch (h : Safe X B) (v : Loaded (X 0) j bs) (e : X 0 (j+957)=s)
    (l : j+1548≤B) : Hot (moving X (wait s)) j s bs := by
  have f : moving X 0=X 0 := by funext i;simp [moving]
  have c := v.launch e
  rw [←f] at c
  have g : wait s≤725 := by cases s <;> decide
  simpa using h.heat c (by omega)

theorem gap (b : Block) (z : Bool) :
    delay b z≤1095 ∧ 2*delay b z≤span b+789 := by
  cases b <;> cases z <;> decide

end Rule30.ForwardLoom.Barrier
