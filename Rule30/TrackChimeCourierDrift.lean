import Rule30.TrackChimeCourierSink

/-! Excluding early starts in the in-flight region. Deep inside
a long itinerary, one hop shifts every relevant western cell left
by one. This enforces a relation on four samples of one column. -/
namespace Rule30.TrackChime.Courier.Sink
open TagRelay.Apex
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 1400000

def broken (x : Row) (t : Nat) :=
  run x (t+73400320+1) sensor ≠
    localRule (run x t sensor) (run x (t+73400320) sensor) (run x (t+146800640) sensor)

variable {x : Row} {k t : Nat} {b : Bool}

theorem concat (n j l : Nat) (y : Row) :
    prepare n (j+l) y=prepare n j (prepare n l y) := by
  induction j with
  | zero => rw [Nat.zero_add];rfl
  | succ j ih => rw [Nat.succ_add,prepare,prepare,ih]

theorem alongPort {y : Row} (g : Port (source x 0 k) (prepare 391 k y) b) (j : Nat) (l : j≤k) :
    Port (view (run x (73400320*j)) (160+↑(k-j))) (prepare 391 (k-j) y) b := by
  have s : Port (source x 0 k) (prepare 391 j (prepare 391 (k-j) y)) b := by
    rw [←concat,Nat.add_sub_of_le l]
    exact g
  have q := ship s
  have e : trip 391 (source x 0 k) j=view (run x (73400320*j)) (160+↑(k-j)) := by
    funext i
    rw [trip,source,run,HiddenTile.Fir.view_run,view,view,view,slow]
    congr 1;omega
  rwa [e] at q

theorem syncPort {y : Row} (g : Port (source x 0 k) (prepare 391 k y) b) (j : Nat) (l : j+73400322≤k)
    (a : Int) (p : -(73401205:Int)≤a) (q : a≤73400320) :
    run x (73400320*(j+1)) a=run x (73400320*j) (a+1) := by
  let i := a-(160+↑(k-(j+1)):Int)
  have h : i<0 := by unfold i;omega
  have u := (alongPort g (j+1) (by omega)).1 i h
  have v := (alongPort g j (by omega)).1 i h
  rw [view,show (160+↑(k-(j+1)):Int)+i=a by unfold i;omega] at u
  rw [view,show (160+↑(k-j):Int)+i=a+1 by unfold i;omega] at v
  rw [u,v]
  have f : (↑(k-(j+1)):Int)=↑k-↑j-1 := by rw [Int.ofNat_sub (by omega : j+1≤k)];omega
  have w : (↑(k-j):Int)=↑k-↑j := by rw [Int.ofNat_sub (by omega : j≤k)]
  apply stable _ _ _ _ h <;> rw [slow] <;> unfold i <;>
    simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_one,f,w] <;> omega

theorem driftsPort {y : Row} (g : Port (source x 0 k) (prepare 391 k y) b) (l : t/73400320+73400322≤k)
    (a : Int) (p : sensor-1≤a) (q : a≤sensor) :
    run x (t+73400320) a=run x t (a+1) := by
  let j := t/73400320
  let u := t%73400320
  have e : t=73400320*j+u := (Nat.div_add_mod ..).symm
  have w : t+73400320=73400320*(j+1)+u := by omega
  rw [w,e,run_add,run_add]
  have z : run (run x (73400320*j)) u (a+1)=run (view (run x (73400320*j)) 1) u a := by
    rw [HiddenTile.Fir.view_run,view,Int.add_comm]
  rw [z]
  apply light_cone
  intro r c d
  rw [view,Int.add_comm]
  exact syncPort g j l r (by unfold sensor u at *;omega) (by unfold sensor u at *;omega)

theorem boundedPort {y : Row} (g : Port (source x 0 k) (prepare 391 k y) b) (h : broken x t) :
    arrival k≤t+5387607416571457 := by
  by_cases a : arrival k≤t+5387607416571457
  · exact a
  apply False.elim
  have b := driftsPort (t:=t) g (by unfold arrival at a;omega) (sensor-1) (by omega) (by omega)
  have c := driftsPort (t:=t+73400320) g (by unfold arrival at a;omega) sensor (by omega) (by omega)
  apply h
  rw [run,step,b,show sensor-1+1=sensor by omega,
    show t+146800640=t+73400320+73400320 by omega,c]

theorem along (g : Launch x k b) (j : Nat) (l : j≤k) :
    Port (view (run x (73400320*j)) (160+↑(k-j))) (prepare 391 (k-j) west) b :=
  alongPort g j l

theorem sync (g : Launch x k b) (j : Nat) (l : j+73400322≤k)
    (a : Int) (p : -(73401205:Int)≤a) (q : a≤73400320) :
    run x (73400320*(j+1)) a=run x (73400320*j) (a+1) :=
  syncPort g j l a p q

theorem drifts (g : Launch x k b) (l : t/73400320+73400322≤k)
    (a : Int) (p : sensor-1≤a) (q : a≤sensor) :
    run x (t+73400320) a=run x t (a+1) :=
  driftsPort g l a p q

theorem bounded (g : Launch x k b) (h : broken x t) :
    arrival k≤t+5387607416571457 :=
  boundedPort g h

end Rule30.TrackChime.Courier.Sink
