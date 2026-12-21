import Rule30.TrackSpoolSpindlePortalValues

/-!
The resident operand pair is observable before each write. Every
aligned write produces a literal new result on the next ray, and
the same operands go on to control each other at the next layer.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Board
open Grid.Revisit.ClockRail.Machine
open Grid.Revisit.ClockRail.Machine.Restart (Op)
open HeadPilot (q)

variable {s k r m : Nat} {a : Bool} {v : List Op}

theorem operands (h : Restart.Valid v (0,a)) (e : Board.count v a=32*k)
    (l : s≤15*k) (w : value r s=2*m) :
    let y := stage v a r s
    y (-17)=false ∧ lo 1 y=Logic.lower m ∧ hi 1 y=Logic.upper m := by
  have u := stateAt h r e l
  rw [w] at u
  have b := adjacent
  have c : q.tap (1+1)= -16 := adjacent.2
  dsimp only
  rw [lo,hi,u _ (by unfold budget;omega) (by omega),u _ (by unfold budget;omega)
    (by omega),u _ (by unfold budget;omega) (by omega)]
  exact Logic.values m

theorem write (h : Restart.Valid v (0,a)) (e : Board.count v a=32*k)
    (l : s≤15*k) (w : value r s=2*m) :
    let y := stage v a r s
    let b := lo 1 y
    let c := hi 1 y
    let z := localAt v a r (visit s+9) (-17)
    y (-17)=false ∧ Signal.emitted y=decide (s=15*k) ∧
    z=(if s=15*k then !(b && c) else b || c) ∧
    (Signal.trial y 8 (-17)≠z ↔ b=c) := by
  have p := (operands h e l w).1
  obtain ⟨a,_,_,g,_,u⟩ := logic h e l w
  simp only [p,Logic.gate,Bool.false_xor,decide_eq_true_iff] at g
  exact ⟨p,a,g,u⟩

theorem retainedBit (h : Restart.Valid v (0,a)) (e : Board.count v a=32*k)
    (l : s+2≤15*k) (w : value r s=2*m) :
    let y := stage v a r s
    let z := stage v a r (s+2)
    let changed : Row := fun i=>if i= -15 then !(y i) else y i
    lo 1 z=(!lo 1 y) ∧ hi 1 z=(hi 1 y ^^ (!lo 1 y)) ∧
    hi 1 (Ruler.frame changed 64)=(!hi 1 z) := by
  have f : visit (s+2^1)≤date (Board.count v a) := by
    rw [e,(aligned k).2];unfold visit;omega
  obtain ⟨_,p,u,_⟩ := advance h f (m:=m) w
  have g := (trial h f (m:=m) w).2.2.1
  rw [changeAt,inverted,Bool.xor_true] at u
  have c : swap 1 (stage v a r s)=(fun i=>
      if i= -15 then !(stage v a r s i) else stage v a r s i) := funext (single _)
  rw [c] at g
  exact ⟨p,u,g⟩

end Board

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
