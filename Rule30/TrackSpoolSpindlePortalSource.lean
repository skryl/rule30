import Rule30.TrackSpoolSpindlePortalSignal

/-!
The edited trials below complement exactly one cell at the time
of emission. Nothing ahead of that signal changes until its
left-moving light front arrives. The generated data bit itself
decides whether this change survives an even-distance operation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Signal
open HeadContact (Clear)
variable {x : Row} {d : Nat}

def alter (x : Row) : Row := fun z=>
  if z= -1 then !(emitted x) else Ruler.frame x 1 z

def trial (x : Row) (d : Nat) := Ruler.frame (alter x) d

theorem outside (x : Row) (d : Nat) (z : Int) (h : z<head d) :
    trial x d z=Ruler.frame x (d+1) z := by
  rw [trial,Nat.add_comm d 1,Ruler.add,Ruler.frame,Ruler.frame]
  apply light_cone
  intro i _ u
  rw [alter,if_neg (by unfold head at h;omega)]

theorem overlay (x : Row) (d : Nat) :
    trial x (d+1) (head (d+1))=
      (Ruler.frame x (d+1) (head (d+1)) ^^
        (Ruler.frame x (d+1) (side d) || trial x d (head d))) := by
  rw [←outside x d (head (d+1)) (by unfold head;omega),
    ←outside x d (side d) (by unfold side;omega)]
  unfold trial
  rw [HeadPilot.tick,show head (d+1)+1=side d by unfold side head;omega,
    show head (d+1)+2=head d by unfold head;omega];rfl

theorem causal (p : Ready x) (c : Clear x (-2) (2*d)) :
    trial x d (head d)=(!Ruler.frame x (d+1) (head d)) := by
  induction d with
  | zero => rw [trial,Ruler.origin,show head 0=(-1:Int) by decide];rfl
  | succ d ih =>
    rw [overlay,step,empty p (c.short (by omega)),ih (c.short (by omega))]
    cases Ruler.frame x (d+1) (head (d+1)) <;>
      cases Ruler.frame x (d+1) (head d) <;> decide

theorem effectEven (p : Ready x) (c : Clear x (-2) (2*d)) (l : 0<d) :
    trial x (d+1) (head (d+1))=
      (Ruler.frame x (d+2) (head (d+1)) ^^ (!x (side d))) := by
  rw [overlay,step,stored p c l,causal p c]
  cases Ruler.frame x (d+1) (head (d+1)) <;>
    cases Ruler.frame x (d+1) (head d) <;> cases x (side d) <;> decide

theorem effectOdd (p : Ready x) (c : Clear x (-2) (2*d+1)) :
    trial x (d+1) (head (d+1))=(!Ruler.frame x (d+2) (head (d+1))) := by
  rw [overlay,step,empty p c,causal p (c.short (by omega))]
  cases Ruler.frame x (d+1) (head (d+1)) <;>
    cases Ruler.frame x (d+1) (head d) <;> decide

end Signal

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
