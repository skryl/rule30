import Rule30.TrackSpoolSpindlePortalSingle

/-!
Rightward timing produces a signal which can travel back to the
left. It crosses a blank carry interval at full speed in physical
coordinates. Its destination is controlled by the current contents
of that interval.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Signal
open HeadContact (Clear)

def head (d : Nat) : Int := -2*↑d-1
def side (d : Nat) : Int := head d-1
def emitted (x : Row) := Ruler.frame x 1 (-1)
def through (x : Row) (d : Nat) := emitted x ^^ decide (d%2=1)
def Ready (x : Row) := x (-2)=true ∧ x (-1)=true

variable {x : Row} {d : Nat}

theorem step (x : Row) (d : Nat) :
    Ruler.frame x (d+2) (head (d+1))=
      (Ruler.frame x (d+1) (head (d+1)) ^^
        (Ruler.frame x (d+1) (side d) || Ruler.frame x (d+1) (head d))) := by
  rw [HeadPilot.tick,show head (d+1)+1=side d by unfold side head;omega,
    show head (d+1)+2=head d by unfold head;omega];rfl

theorem front (p : Ready x) (c : Clear x (-2) (2*d+1)) :
    Ruler.frame x (d+1) (head (d+1))=(!x (head (d+1))) := by
  have h := c.complement p.1 (by omega)
  rw [HeadContact.write,show (2*d+1+1)/2=d+1 by omega,
    show (-2:Int)-↑(2*d+1:Nat)=head (d+1) by unfold head;omega] at h
  exact h

theorem stored (p : Ready x) (c : Clear x (-2) (2*d)) (l : 0<d) :
    Ruler.frame x (d+1) (side d)=x (side d) := by
  have g := c.complement p.1 (by omega)
  rw [HeadContact.write,show (2*d+1)/2=d by omega,
    show (-2:Int)-↑(2*d:Nat)=side d by unfold side head;omega] at g
  have h := (c.short (show 2*d-1≤2*d by omega)).complement p.1 (by omega)
  rw [HeadContact.write,show (2*d-1+1)/2=d by omega,
    show (-2:Int)-↑(2*d-1:Nat)=head d by unfold head;omega,
    c _ (by unfold head;omega) (by unfold head;omega)] at h
  rw [HeadPilot.tick,show side d+1=head d by unfold side;omega,h,g,localRule]
  simp

theorem empty (p : Ready x) (c : Clear x (-2) (2*d+1)) :
    Ruler.frame x (d+1) (side d)=false := by
  by_cases z : d=0
  · subst d
    rw [HeadPilot.tick,Ruler.origin,show side 0=(-2:Int) by decide,
      show (-2:Int)+1= -1 by decide,p.1,p.2,localRule]
    simp
  rw [stored p (c.short (by omega)) (by omega)]
  exact c _ (by unfold side head;omega) (by unfold side head;omega)

theorem pass (p : Ready x) (c : Clear x (-2) (2*d)) :
    Ruler.frame x (d+1) (head d)=through x d := by
  induction d with
  | zero => simp [through,emitted,head]
  | succ d ih =>
    have u := c.short (show 2*d+1≤2*(d+1) by omega)
    rw [step,front p u,empty p u,ih (c.short (by omega)),
      c (head (d+1)) (by unfold head;omega) (by unfold head;omega),through,through]
    by_cases z : d%2=1
    · simp [z,show (d+1)%2=0 by omega]
    simp [z,show (d+1)%2=1 by omega]

theorem even (p : Ready x) (c : Clear x (-2) (2*d)) (l : 0<d) :
    Ruler.frame x (d+2) (head (d+1))=
      (Ruler.frame x (d+1) (head (d+1)) ^^ (x (side d) || through x d)) := by
  rw [step,stored p c l,pass p c]

theorem odd (p : Ready x) (c : Clear x (-2) (2*d+1)) :
    Ruler.frame x (d+2) (head (d+1))=
      (x (head (d+1)) ^^ through x (d+1)) := by
  rw [step,front p c,empty p c,pass p (c.short (by omega)),through,through]
  by_cases z : d%2=1
  · rw [decide_eq_true z,decide_eq_false (by omega)]
    cases x (head (d+1)) <;> cases emitted x <;> decide
  rw [decide_eq_false z,decide_eq_true (by omega)]
  cases x (head (d+1)) <;> cases emitted x <;> decide

end Signal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
