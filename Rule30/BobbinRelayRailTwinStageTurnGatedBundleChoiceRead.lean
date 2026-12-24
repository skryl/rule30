import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceRun
import Rule30.BobbinRelayRailTwinSample

/-!
Physical front and rear reads on the original shifted row. The last
trit of the retained marker also reports the original nonzero bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def frontTime (B m r : Nat) := 4828+15*B+1140*m+15*r
def rearTime (d m r : Nat) := 28+date (d+1687*m) (15*(behind m+r)+1)
def markTime (d m r : Nat) := 28+date (d+1687*m) (15*(behind m+r)+15)
def bit (y : Row) (m t : Nat) := Rule30.run y t (↑t-↑(6603+1687*m : Nat))

variable {x s : Tape} {n B i j m r d : Nat} {a b : Bool}

theorem cell (x : Tape) (n m t : Nat) :
    bit (Double.config x n) m t=steps x t (n+7010+1687*m) := by
  rw [bit,Double.translate,←run_eq]
  dsimp only [atTime,Cascade.frame]
  congr 1 <;> omega

theorem frontRead (p : Reread.Ready x n (B+i) j a (stock m s)) (l : Rear.cost j≤i)
    (u : r≤i-Rear.cost j) :
    bit (Double.config x n) m (frontTime B m r)=(r != i-Rear.cost j) := by
  have t := (result p l).1.front
  rw [show cut n m=n+7010+1687*m+1 by unfold cut;omega] at t
  have e := forward_sample (r:=forward B m+r) t (by omega)
  rw [run_eq,←steps_add] at e
  rw [cell,show frontTime B m r=28+15*(forward B m+r) by unfold forward frontTime;omega,e]
  apply Bool.eq_iff_iff.mpr
  simp

theorem inverse (p : Reread.Ready x n (B+i) j a (stock m s)) (u : r≤update j m) :
    passes (steps x 28) (15*(behind m+r)+1) (n+7010+1687*m)=(r==update j m) := by
  have t := strip (staged p).1.rear
  rw [show cut n m=n+7010+1687*m+1 by unfold cut;omega] at t
  rw [rear_sample t (r:=behind m+r) (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp

theorem marker (h : At x (n+1) (Flip.line b r)) :
    passes x (15*r+15) n=(!b) := by
  rw [←Choice.bitTrain] at h
  have t := splitTrain (k:=r) (d:=0) h
  rw [passes_add]
  cases b
  · exact peek (k:=14) (q:=hot) t rfl
  exact peek (k:=14) (q:=cold) t rfl

theorem small (l : 885+15*j≤d) (m : Nat) :
    15*(behind m+update j m)+15≤d+1687*m := by
  cases j <;> simp [behind,update] at l ⊢ <;> omega

theorem rearRead (p : Reread.Ready x n (B+i) j a (stock m s)) (u : r≤update j m)
    (v : n+7011≤d) (w : 885+15*j≤d) :
    bit (Double.config x n) m (rearTime d m r)=(r==update j m) := by
  have t := small w m
  rw [cell,rearTime,steps_add,←run_eq,observe _ _ _ _ (by omega) (by omega)]
  exact inverse p u

theorem markRead (p : Reread.Ready x n (B+i) j a (stock m s))
    (v : n+7011≤d) (w : 885+15*j≤d) :
    bit (Double.config x n) m (markTime d m (update j m))=(j != 0) := by
  have u := (staged p).1.rear
  rw [show cut n m=n+7010+1687*m+1 by unfold cut;omega] at u
  have t := small w m
  rw [cell,markTime,steps_add,←run_eq,observe _ _ _ _ (by omega) (by omega)]
  exact marker u

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
