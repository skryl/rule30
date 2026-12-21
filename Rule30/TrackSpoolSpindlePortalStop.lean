import Rule30.TrackSpoolSpindlePortalFinite

/-!
An aligned source emits an actual release cell alongside the
growing register on the terminal strobe. Its role is local and
causal. On all preceding strobes the output toggles and then
toggles again. At release the first toggle is inhibited.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

open HeadPilot (q)

theorem aligned (k : Nat) : phase false (32*k)=false ∧ date (32*k)=visit (15*k) := by
  have h : phase false (32*k)=false := by simp [phase,show 32*k%2=0 by omega]
  refine ⟨h,?_⟩
  rw [date,h,show age false=23 by rfl];unfold visit;omega

theorem pairClock (t : Nat) : Ruler.frame HeadPilot.flat t (-1)=decide (t%2=1) ∧
    Ruler.frame HeadPilot.flat t (-2)=decide (t%2=1) := by
  induction t with
  | zero => rw [Ruler.origin];decide
  | succ t ih =>
    rw [HeadPilot.tick,HeadPilot.tick,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,
      show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide,ih.1,ih.2,
      HeadPilot.alternating _ _ (by omega),HeadPilot.alternating _ _ (by omega)]
    by_cases e : t%2=1
    · rw [decide_eq_true e,decide_eq_false (by omega),decide_eq_true (by omega),decide_eq_false (by omega)]
      decide
    rw [decide_eq_false e,decide_eq_true (by omega),decide_eq_false (by omega),decide_eq_true (by omega)]
    decide

theorem two (s : Nat) : q.stream s (-1)=true ∧ q.stream s (-2)=true := by
  rw [HeadPilot.reference]
  have e := pairClock (32*s+1)
  rw [decide_eq_true (by omega)] at e
  exact e

namespace Board
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)

variable {s k : Nat} {a : Bool} {v : List Op}

theorem stateAt (h : Restart.Valid v (0,a)) (r : Nat)
    (e : Board.count v a=32*k) (l : s≤15*k) :
    ∀z,-↑(4*budget v:Nat)≤z → z<0 →
      stage v a r s z=q.stream (value r s) z := by
  intro z p u
  rw [stage,retained _ _ _ _ _ p]
  exact (active h r).seen (s:=s) (by rw [e,(aligned k).2];unfold visit;omega) z u

theorem line (h : Restart.Valid v (0,a)) (r : Nat)
    (e : Board.count v a=32*k) (l : s≤15*k) :
    stage v a r s 0=false ∧
    (stage v a r s 0 || stage v a r s 1)=decide (s<15*k) := by
  have g := (active h r).toActive
  rw [e] at g
  unfold stage
  rw [retained _ _ _ _ _ (by omega),retained _ _ _ _ _ (by omega)]
  by_cases z : s=15*k
  · rw [z,decide_eq_false (by omega),←(aligned k).2]
    have u := g.arrived
    rw [(aligned k).1] at u
    exact u
  have u := g.idle (t:=visit s) (by rw [(aligned k).2];unfold visit;omega)
  rw [decide_eq_false (by unfold visit;omega)] at u
  rw [decide_eq_true (by omega)]
  exact u

theorem release (h : Restart.Valid v (0,a)) (r : Nat)
    (e : Board.count v a=32*k) (l : s≤15*k) :
    localAt v a r (visit s+1) (-1)=decide (s=15*k) ∧
    localAt v a r (visit s+1) (-2)=false ∧
    localAt v a r (visit s+2) (-3)=(stage v a r s (-3) ^^ decide (s<15*k)) := by
  have a1 := (stateAt h r e l (-1) (by unfold budget;omega) (by decide)).trans (two _).1
  have a2 := (stateAt h r e l (-2) (by unfold budget;omega) (by decide)).trans (two _).2
  have u := line h r e l
  rw [←later,←later,show (2:Nat)=1+1 by decide]
  rw [HeadPilot.tick,HeadPilot.tick,HeadPilot.tick,Ruler.origin,HeadPilot.tick,HeadPilot.tick,
    HeadPilot.tick,Ruler.origin]
  rw [show (-3:Int)+1= -2 by decide,show (-3:Int)+2= -1 by decide,show (-2:Int)+1= -1 by decide,
    show (-2:Int)+2=0 by decide,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide]
  simp only [a1,a2,u.1,localRule]
  have w := u.2
  rw [u.1,Bool.false_or] at w
  rw [w]
  by_cases z : s=15*k
  · simp [z]
  simp [z,show s<15*k by omega]

end Board

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
