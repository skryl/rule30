import Rule30.MovingReelFiniteResult

/-! A single diagnostic inversion at the generated moving head swaps the entire future. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

variable (d : Dock) (k : Nat) (v : Bool)

theorem swap :
    Retry.toggle (run (seed d k v) d.time) d.pin=run (seed d k (!v)) d.time := by
  funext i
  by_cases z : i=d.pin
  · rw [z,Retry.toggle,if_pos rfl,contact,contact]
  rw [Retry.toggle,if_neg z,mounted,mounted,board,board,Dock.board,Dock.board,if_neg z,if_neg z]

theorem diagnostic (l : 102≤d.m) (t : Nat) :
    let y := Retry.toggle (run (seed d k v) d.time) d.pin
    let e := v=true ∧ event d k (d.time+t)
    (Short.token.fires (run y t) ↔ e) ∧ (Short.hit y t ↔ e) := by
  have b : Short.hit (run (seed d k (!v)) d.time) t ↔
      Short.hit (seed d k (!v)) (d.time+t) := by
    unfold Short.hit Short.Matches
    refine forall_congr' fun j => ?_
    dsimp only
    rw [←run_add,Nat.add_assoc]
  have a := signal d k (!v) l (d.time+t)
  dsimp only
  rw [swap,←run_add,b]
  rw [show ((!v)=false) ↔ v=true by cases v <;> decide] at a
  exact a

theorem switched (n r : Nat) :
    let q := dock n (2*r+1)
    let y := Retry.toggle (run (start n r v) q.time) q.pin
    (Short.token.eventually y ↔ v=true) ∧ ((∃t,Short.hit y t) ↔ v=true) := by
  dsimp only
  rw [start,installed,row]
  have h := diagnostic _ (2*r+1) v (far n (2*r+1))
  have a : ∃t,event (dock n (2*r+1)) (2*r+1) ((dock n (2*r+1)).time+t) := by
    exact ⟨10*(dock n (2*r+1)).m+14993,0,by omega,by unfold lead;omega⟩
  constructor
  · constructor
    · rintro ⟨t,w⟩
      exact ((h t).1.mp w).1
    intro g
    obtain ⟨t,p⟩ := a
    exact ⟨t,(h t).1.mpr ⟨g,p⟩⟩
  constructor
  · rintro ⟨t,w⟩
    exact ((h t).2.mp w).1
  intro g
  obtain ⟨t,p⟩ := a
  exact ⟨t,(h t).2.mpr ⟨g,p⟩⟩

end Finite
end Retry
end Rule30.MovingReel
