import Rule30.LampStopBorrowToggleIntervene

/-! The opposite execution controls every future stationary observation
after the one-site intervention. The incoming toggle's earlier pulse has
already happened by the time the intervention is made. -/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600

namespace Contact
open Watch (detector)
variable {f : Program} {s : Bool} {x : Row} {k : Nat}

theorem near_start (h : Fits x (board f s)) (g : f k=true) (n : Nat) :
    Strip (run (flip x k) (2+24*n)) (-23) 24 (record f (!s) (4*k+2+n)).bits := by
  intro i l
  rw [follows h g n _ (by omega)]
  exact face_sites _ _ _ l

theorem later (h : Fits x (board f s)) (g : f k=true) (n t : Nat) (l : t<24) :
    detector.fires (run (flip x k) (2+24*n+t)) ↔
    detector.fires (run (board f (!s)) (96*k+48+24*n+t)) := by
  have w : Fits (board f (!s)) (board f (!s)) := fun _ _ => rfl
  rw [show 96*k+48+24*n=24*(4*k+2+n) by omega,Watch.window w _ _ l,run_add]
  apply Watch.measured (legal f (!s) _) (near_start h g n) _ l
  rw [←run_add,show 2+24*n+24=2+24*(n+1) by omega]
  exact near_start h g (n+1)

theorem quiet (h : Fits x (board f s)) (k t : Nat) (l : t<2) :
    ¬detector.fires (run (flip x k) t) := by
  intro e
  have z : ∀i : Int,i≤ -11 → atPin x k i=flip x k i := by
    intro i b
    rw [flip,HiddenTile.Relay.put,if_neg (by omega)]
  have m : detector.fires (run x (96*k+46+t)) := by
    rw [run_add]
    intro i
    have q : i.val<7 := i.isLt
    exact (Periodic.cone z t (detector.start+↑i.val) (by
      change -19+↑i.val+↑t≤(-11:Int);omega)).trans (e i)
  have := ((Watch.exact_time h _).mp m).1
  omega

theorem alarms (h : Fits x (board f s)) (g : f k=true) (t : Nat) :
    let u := 96*k+46+t
    detector.fires (run (flip x k) t) ↔
      u%96=24 ∧ value f s (u/96)=false ∧ f (u/96)=true := by
  dsimp only
  by_cases a : t<2
  · simp [quiet h k t a,show (96*k+46+t)%96≠24 by omega]
  have d := later h g ((t-2)/24) ((t-2)%24) (by omega)
  rw [show 2+24*((t-2)/24)+(t-2)%24=t by omega,
    show 96*k+48+24*((t-2)/24)+(t-2)%24=96*k+46+t by omega] at d
  have w : Fits (board f (!s)) (board f (!s)) := fun _ _ => rfl
  rw [d,Watch.exact_time w,opposite]
  simp

end Contact
end Rule30.LampStop.Borrow.Toggle
