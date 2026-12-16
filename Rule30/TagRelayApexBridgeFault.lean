import Rule30.TagRelayApexBridgeEcho
import Rule30.TagRelayApexLossReceiver

/-! The Cross receiver still decodes the phase-five message after losing the first high of the generated 0110. This recovers all moving instructions and the western tape. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open HiddenTile.Holly.Home.Four (Store)
open Fir (view)
open Ruler (frame)
open Rule30.Packet (Has)
open Sixteen.Switch (Table Program)
namespace Bridge.Fault
set_option maxHeartbeats 1200000
variable {x v y : Row} {n t : Nat} {i : Nibble}

theorem received (g : Ready x (Cross.issue n y) 5) (l : 148≤n) :
    Routing.Op.LeftEq (view (run (Loss.erase x) (1345+10*n)) (↑n-1150)) (Cross.supply y) ∧
    Has (view (run (Loss.erase x) (1345+10*n)) (↑n-1150)) 0 38 (Cross.message 5) := by
  have h := Loss.receive (r:=Cross.reader) (y:=Cross.supply y) g l
    Cross.aligned Cross.quiet (Cross.recognized 5)
  have a : Cross.reader.width=1518 := rfl
  have b : Cross.reader.ticks=1249 := rfl
  rwa [Loss.flight,a,b,show 96+10*n+1249=1345+10*n by omega,
    show (n:Int)-881-↑(1518:Nat)+↑(1249:Nat)=↑n-1150 by omega] at h

theorem arrived (g : Ready x (Cross.issue n y) 5) (l : 148≤n) :
    Store (view (run (Loss.erase x) (1515+10*n)) (↑n-1229)) y (Cross.arrive 5) := by
  have u := received g l
  have w := Cross.landed u.1 u.2
  have e : view (run (view (run (Loss.erase x) (1345+10*n)) (↑n-1150)) 170) (-79)=
      view (run (Loss.erase x) (1515+10*n)) (↑n-1229) := by
    funext j
    rw [Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at w

theorem returned (p : Program) (g : Ready x (drive p y) 5) :
    Ready (run (Loss.erase x) (date p-2066)) y (station p 5) := by
  rw [drive] at g
  have m := Sixteen.Switch.execute p (arrived g (by unfold gap;omega))
  have w := Lift.landed m
  have e : view (run (view (run (view (run (Loss.erase x) (1515+10*gap p)) (↑(gap p)-1229))
      (Sixteen.Switch.ticks p)) (-↑(Sixteen.Switch.distance p))) 443) (-170)=
      run (Loss.erase x) (date p-2066) := by
    funext j
    rw [Fir.view_run,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view,date,gap]
    have z (u v : Nat) (a b : Int) (h : u=v) (k : a=b) :
        run (Loss.erase x) u a=run (Loss.erase x) v b := by rw [h,k]
    exact z _ _ _ _ (by omega) (by omega)
  rwa [e] at w

theorem recovered (p : Program) (g : Ready x (drive p y) i) :
    Ready (run (Loss.erase x) (date p-2066)) y (station p i) := by
  by_cases a : i=5
  · subst i
    exact returned p g
  have h := g
  rw [drive,Cross.issue] at h
  rw [Loss.unchanged h (by unfold gap;omega) a,←run_add,
      Nat.add_sub_of_le (by unfold date;omega)]
  exact send p g

theorem update (F : Table) (g : Ready x ((compile F).tape y) i) :
    Ready (run (Loss.erase x) 539612) y (F i) := by
  have e := recovered (script F) (y:=y) g
  rwa [duration,state] at e

end Bridge.Fault


end Rule30.TagRelay.Apex
