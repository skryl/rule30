import Rule30.ForwardLoomBraidCascadeContact

/-! State the three interventions in ordinary coordinates, all
relative to the beginning of the first of the three rounds. -/
namespace Rule30.ForwardLoom.Braid.Cascade
open Routing.Op (LeftEq)
open Packet (Has)

def amended (x : Row) (u v w : Bool) :=
  let first := edit (run x 9) 1 u
  let middle := edit (run first 13) (-9) v
  let last := edit (run middle 13) (-19) w
  run last 4 (-15)

theorem editView (x : Row) (i : Int) (v : Bool) :
    edit (view x i) 1 v=view (edit x (i+1) v) i := by
  funext j
  simp only [view,edit]
  split <;> split <;> first | rfl | omega

theorem forceView (x : Row) (i : Int) (v : Bool) :
    force (view (run x 4) i) v=view (run (edit (run x 13) (i+1) v) 4) (i-10) := by
  funext j
  rw [force,view_run,←run_add,editView,view_run,view,view,view]
  congr 1
  omega

theorem route (x : Row) (u v w : Bool) : amended x u v w=fired x u v w 15 := by
  have h : force x u=view (run (edit (run x 9) 1 u) 4) (-10) := rfl
  rw [fired,h,forceView,forceView]
  rfl

def Trigger (p : Plan) (k : Nat) :=
  p k=false ∧ p (k+1)=false ∧ p (k+2)=false ∧ p (k+3)=true ∧ p (k+4)=false

theorem ready (p : Plan) (k : Nat) {x : Row} (h : Window x p (k+2))
    (t : Trigger p k) : Ready x := by
  obtain ⟨a,b,c,_,_⟩ := t
  unfold Window at h
  rw [show k+2+3=k+5 by omega,show k+2+4=k+1+5 by omega,future,future,a,b,c] at h
  have z : ∀i j m : Bool,stored i j m false false false=
      (if m && !(i && j) then 145 else 16529) := by decide +kernel
  unfold Holds at h
  rw [z] at h
  exact ⟨_,h⟩

theorem contact (p : Plan) (e : Row) (k : Nat) (t : Trigger p k) (u v w : Bool) :
    let x := atTurn (board p e) (k+2)
    run x 9 1=false ∧ run (force x u) 9 1=true ∧ run (force (force x u) v) 9 1=true ∧
    amended x u v w=result u v w ∧ LeftEq (fired x u v w) (p.deck (k+5)) ∧
      Has (fired x u v w) 0 15 (stageThree v w (p (k+5))) := by
  obtain ⟨l,h⟩ := runAll p e (k+2)
  have a := installed p (k+2)
  have b := installed p (k+3)
  rw [Plan.apply,show k+2+1=k+3 by omega,t.2.2.2.1] at a
  rw [Plan.apply,show k+3+1=k+4 by omega,t.2.2.2.2] at b
  dsimp only
  rw [route]
  exact fire (l.trans a) b (installed p (k+4)) (ready p k h t) u v w

end Rule30.ForwardLoom.Braid.Cascade
