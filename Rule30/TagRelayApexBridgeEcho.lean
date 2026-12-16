import Rule30.TagRelayApexBridgeColumn
import Rule30.TagRelayApexBridgeMoving
import Rule30.TagRelayApexReset
import Rule30.TagRelayApexBeaconLongTable

/-! The full sensor trace of an arbitrary stationary sixteen-state controller, including every tick between visits. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open Fir (view)
open Sixteen.Switch (Program Table)
set_option maxHeartbeats 900000
namespace Bridge

variable {x v y : Row} {i a : Nibble} {t : Nat} {f : Nat → Table}

/-- From Cross through all moving operations and Lift, the west input
alone determines every off-sample reading on the sensor column. -/
theorem sameColumn (p : Program) (g : Ready x (drive p y) i) (h : Ready v (drive p y) a)
    (l : t≤date p) (d : t≠2115) : run x t sensor=run v t sensor := by
  have b : 1249≤gap p := by unfold gap;omega
  rw [drive] at g h
  by_cases c : t≤3581+10*gap p
  · exact cross g h b c d
  let u := 3581+10*gap p
  let j := (↑(gap p):Int)-1229
  have w := moving p (Cross.arrived g (by omega)) (Cross.arrived h (by omega))
    (t:=t-u) (j:=sensor-j)
    (by unfold u gap date at *;omega) (by unfold j sensor gap;omega)
  rw [Fir.view_run,Fir.view_run,view,view,←run_add,←run_add,
    show 3581+10*gap p+(t-u)=t by unfold u at *;omega,
    show (↑(gap p):Int)-1229+(sensor-j)=sensor by unfold j;omega] at w
  exact w

theorem audible (p : Program) : Echo.Audible (command p) := by
  refine ⟨by change 2115<date p;unfold date;omega,?_,?_⟩
  · intro x y i g
    change Ready x (drive p y) i at g
    rw [drive,Cross.issue] at g
    exact Reset.value g (by unfold gap;omega)
  intro x v y i a t g h l d
  exact sameColumn p (y:=y) g h l d

theorem audibleCompile (F : Table) : Echo.Audible (compile F) := by
  have e := audible (script F)
  change 2115<date (script F) ∧ _ ∧ _ at e
  refine ⟨by change 2115<541678;decide,e.2.1,?_⟩
  intro x v y i a t g h l d
  exact sameColumn (script F) (y:=y) g h (by rw [duration];exact l) d

open Beacon.Long (program)

theorem sample (g : Ready x (Stream.tape (program f) 0) i) (n : Nat) :
    run x (541678*n+2115) sensor=decide (Beacon.Long.state f i n=5) := by
  have w := Echo.mark (p:=program f) (fun k => audibleCompile (f k)) g n
  rwa [Echo.sample,(Beacon.Long.computed f i n).1,(Beacon.Long.computed f i n).2] at w

theorem trace (g : Ready x (Stream.tape (program f) 0) i)
    (h : Ready v (Stream.tape (program f) 0) a) (t : Nat) :
    run x t sensor≠run v t sensor ↔
      ∃n,t=541678*n+2115 ∧ (Beacon.Long.state f i n=5 ↔ Beacon.Long.state f a n≠5) := by
  rw [Echo.trace (p:=program f) (fun k => audibleCompile (f k)) g h t]
  apply exists_congr
  intro n
  rw [Echo.sample,(Beacon.Long.computed f i n).1,(Beacon.Long.computed f i n).2,(Beacon.Long.computed f a n).2]

theorem quiet (g : Ready x (Stream.tape (program f) 0) i)
    (h : Ready v (Stream.tape (program f) 0) a) :
    (∀t,run x t sensor=run v t sensor) ↔ ∀n,(Beacon.Long.state f i n=5 ↔ Beacon.Long.state f a n=5) := by
  rw [Echo.quiet (p:=program f) (fun k => audibleCompile (f k)) g h]
  apply forall_congr'
  intro n
  rw [(Beacon.Long.computed f i n).2,(Beacon.Long.computed f a n).2]

end Bridge


end Rule30.TagRelay.Apex
