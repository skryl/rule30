import Rule30.TrackGraftSupply

/-! Launch a physical signal from a single ordinary lane with one
additional western tail. Its report depends on the measured Y high
at site 87 and comes one full generation boundary later. -/
namespace Rule30.TrackGraft
open TrackBrake (view digit)
set_option Elab.async false
set_option maxHeartbeats 1200000

def Portal (x : Row) (d : Nat) (b : Bool) :=
  ∀j : Int,j≤69 → x (↑(endTime d)+j)=frontRow (leadTime d) b j

variable {x : Row} {d : Nat} {b : Bool}

theorem Portal.transfer (h : Portal x d b) (t : Nat) (j : Int) (u : j≤69) :
    run x t (↑(endTime d)+j-t)=view (frontRow (leadTime d) b) t j :=
  TrackBrake.cone (a:=↑(endTime d)) (j:=j) (fun i _ a => h i (by omega))

theorem Portal.pre (h : Portal x d b) (t : Nat) (l : t<leadTime d) :
    run x t 69=false := by
  let n := leadTime d-t+14
  have r := congrFun (front_west b (leadTime d) t (by omega)) n
  rw [TrackBrake.west,waiting _ _ (by unfold n;omega),←h.transfer _ _ (by omega)] at r
  rwa [show ↑(endTime d)+(-1-↑n)-↑t=(69:Int) by unfold n;rw [spacing];omega] at r

theorem final_shape (b : Bool) (d : Nat) : pattern b (2*(d+1)+1)=pattern b 3 := by
  simp only [pattern,show 2*(d+1)+1≠0 by omega,show 2*(d+1)+1≠1 by omega,
    show TrackBrake.phase (2*(d+1)+1)=TrackBrake.phase 3 by
      unfold TrackBrake.phase;rw [decide_eq_true (by omega)];rfl,
    if_false]
  rfl

theorem Portal.staged (h : Portal x d b) : Stage (run x (leadTime d)) b := by
  intro i u
  have e := h.transfer (leadTime d) (i-84) (by omega)
  rw [show ↑(endTime d)+(i-84)-↑(leadTime d)=i by rw [spacing];omega] at e
  rw [e]
  by_cases l : i<84
  · have a := congrFun (front_west b (leadTime d) (leadTime d) (Nat.le_refl _)) (83-i).toNat
    rw [TrackBrake.west,Nat.sub_self,TrackBrake.prior,schedule,
      show -1-↑(83-i).toNat=i-84 by omega,show 83-↑(83-i).toNat=i by omega] at a
    rw [a,scene,scene]
    simp only [if_pos l]
  have q := TrackBrake.cone (a:=0) (t:=leadTime d) (j:=i-84)
    (x:=frontRow (leadTime d) b) (y:=digit b.toNat) (by
      intro j m g;rw [Int.zero_add,front_east _ _ _ (by omega)])
  rw [Int.zero_add] at q
  rw [q,leadTime,TrackBrake.release,runs _ _ _ (by omega),final_shape,
    scene,if_neg (by omega),if_neg l]

theorem Portal.criterion (h : Portal x d b) (t : Nat) :
    alarm.fires (run x t) ↔ t=endTime d ∧ b=true := by
  by_cases l : t<leadTime d
  · exact iff_of_false (fun r => Bool.false_ne_true ((h.pre t l).symm.trans (ends_of_alarm r).2))
      (fun g => by rw [g.1,spacing] at l;omega)
  obtain ⟨s,rfl⟩ : ∃s,t=leadTime d+s := ⟨t-leadTime d,by omega⟩
  rw [run_add,h.staged.exact,spacing,Nat.add_left_cancel_iff]

theorem Portal.causal (h : Portal x d true) :
    let y := run x (leadTime d)
    y 87=true ∧ alarm.fires (run x (endTime d)) ∧ ¬alarm.fires (run (flip y 87) 84) := by
  rw [spacing,run_add]
  exact h.staged.interrupt

end Rule30.TrackGraft
