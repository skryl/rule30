import Rule30.ComplexityBoundaryClock
import Rule30.GridRevisitVisitQuadPulseBeatWind

/-!
All observations are taken directly on one orbit. The two sites of cut
r are t+2-r and t+1-r at tick t. A copy transmitted w rays west and d
ticks later is compared at cuts r and r+w.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit)
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Field.Lift.Border
variable {x : Row} {r t i w d l p : Nat} {a : Ray}

def past (x : Row) (r t : Nat) : Ray := fun i => trit x r (t-i)
def atEnd (x : Row) (r t : Nat) : Tape := fun i => frame x (t+1) (-↑(r+i:Nat))

theorem backward (x : Row) (r t : Nat) :
    (trit x r t).next (frame x (t+1) (-↑r))=trit x (r+1) t := by
  rw [trit,trit,Three.drift,show -↑r+1=(1-↑r:Int) by omega,show -↑r+2=(2-↑r:Int) by omega,
    show 2-↑(r+1:Nat)=(1-↑r:Int) by omega,show 1-↑(r+1:Nat)=(-↑r:Int) by omega]
  cases frame x t (2-↑r) <;> cases frame x t (1-↑r) <;> cases frame x t (-↑r) <;> rfl

theorem newest (x : Row) (r t : Nat) :
    (trit x (r+1) t).bit=frame x t (-↑r) := by
  rw [trit,show 1-↑(r+1:Nat)=(-↑r:Int) by omega]
  cases frame x t (2-↑(r+1:Nat)) <;> cases frame x t (-↑r) <;> rfl

theorem measured (x : Row) (r t w : Nat) :
    Same (send (atEnd x r t) (past x r t) w) (past x (r+w) t) (t+1) := by
  induction w with
  | zero => exact fun _ _ => rfl
  | succ w ih =>
    intro i h
    rw [send]
    induction i with
    | zero =>
      rw [move,ih _ (by omega),←Nat.add_assoc,past,past,Nat.sub_zero]
      exact backward x (r+w) t
    | succ i rec =>
      rw [move,ih _ h,rec (by omega),←Nat.add_assoc,past,past,past,newest,
        show t-i=t-(i+1)+1 by omega,backward]

def Delay (x : Row) (r w d t : Nat) :=
  ∀j, j+d≤t → trit x (r+w) (j+d)=trit x r j

theorem delayed (h : Delay x r w d t) :
    Lag (atEnd x r t) (past x r t) w d (t+1-d) := by
  intro i e
  rw [measured x r t w _ (by omega),past,past,
      show t-i=t-(i+d)+d by omega,h _ (by omega)]

theorem ordinary (h : Delay x r w d t) (pos : 0<d) (cyc : Cycle a p) (pp : 0<p)
    (size : p*2^w+d≤t+1) (e : Same (past x r t) a (p*2^w+d)) :
    ∀j≤t,trit x r j=a (t-j) := by
  intro j l
  have g := general (delayed h) pos cyc pp (by omega) e (t-j) (by omega)
  rwa [past,show t-(t-j)=j by omega] at g

theorem twelve (h : Delay x r w d t) (pos : 0<d)
    (size : 47*w+22+d≤t+1) (e : Same (past x r t) clock (47*w+22+d)) :
    ∀j≤t,trit x r j=clock (t-j) := by
  intro j l
  have g := linear (delayed h) pos (by omega) e (t-j) (by omega)
  rwa [past,show t-(t-j)=j by omega] at g

end Field.Lift.Border
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
