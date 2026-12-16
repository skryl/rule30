import Rule30.QueueDialHarpTrace

/-! An edit is applied once at the actual emitted cell. The resulting future trajectory is ordinary Rule 30. -/
namespace Rule30.Penta.Dial.Harp
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed
open Quint (pick)

def first (x : Row) (j : Nat) (d : Bool) :=
  Quint.change (run x (39*launch j+8)) d (site (launch j))
def revised (x : Row) (j : Nat) (d : Bool) := next (stage x j) d
def reading (x : Row) (j : Nat) (d : Bool) (k : Nat) :=
  run (first x j d) (39*k-(39*launch j+8)) (site k)
def nextPulse (x : Row) (j : Nat) (d : Bool) (k : Nat) :=
  run (first x j d) (39*k+8-(39*launch j+8)) (site k)

theorem cut (x : Row) (j : Nat) (d : Bool) :
    sample (stage x j) d=fun i => first x j d (i-18*↑(slot j)) := by
  funext i
  have p := translate x j 86 i
  rw [sample,first,launch,show 39*(slot j+2)+8=39*slot j+86 by omega,
    Quint.change,Quint.change]
  split
  · rw [Recurrent.toggle,Recurrent.toggle,p,site]
    split <;> split <;> first | rfl | omega
  exact p

theorem shift (x : Row) (j : Nat) (d : Bool) (t : Nat) (i : Int) :
    run (revised x j d) t i=run (first x j d) (343+t) (i-18*↑(slot (j+1))) := by
  unfold revised next
  rw [cut,Recurrent.translate,←run_add,Recurrent.translate]
  unfold slot
  congr 1 <;> omega

theorem relative (x : Row) (j t : Nat) (d : Bool) :
    reading x j d (slot (j+1+t))=early (revised x j d) (slot t) ∧
    nextPulse x j d (slot (j+1+t))=late (revised x j d) (slot t) := by
  rw [reading,nextPulse,early,late,shift,shift]
  unfold launch site slot
  constructor <;> congr 1 <;> omega

theorem revisedRun (h : Runs x a b) (j : Nat) (d : Bool) :
    Runs (revised x j d) (pick b a j) (pick a b j ^^ d) := transfer (stages h j) d

theorem exactLane (h : Runs x a b) (j k : Nat) (d : Bool) (l : j<k) :
    reading x j d (slot k)=(early x (slot k) ^^ (d && decide (j%2=k%2))) := by
  let t := k-j-1
  have f : k=j+1+t := by unfold t;omega
  rw [f,(relative x j t d).1,incoming (revisedRun h j d),incoming h]
  cases decideEq : decide (j%2=(j+1+t)%2) <;>
    simp only [decide_eq_false_iff_not,decide_eq_true_eq,Bool.and_false,Bool.and_true,Bool.xor_false] at *
  all_goals
    unfold pick
    split <;> split <;> split <;> first | rfl | omega

theorem recompute (h : Runs x a b) (j k : Nat) (d : Bool) (l : j<k) :
    nextPulse x j d (slot k)=
      (reading x j d (slot k) && !reading x j d (slot (k+1))) := by
  let t := k-j-1
  have f : k=j+1+t := by unfold t;omega
  rw [f,(relative x j t d).2,(relative x j t d).1,Nat.add_assoc j.succ,
    (relative x j (t+1) d).1,gate (revisedRun h j d)]

end Rule30.Penta.Dial.Harp
