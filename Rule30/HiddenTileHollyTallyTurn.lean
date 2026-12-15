import Rule30.HiddenTileHollyTallyPin

/-! One complete station period. The flight arrives at the usual tick
59241. Its remaining 792 commands bring the resulting count to the original three sites. -/
namespace Rule30.HiddenTile.Holly.Home.Tally
open Recurrent (frame frame_add)
open Fir (view)
open Hub (replace)


abbrev Op := Bool
def count (i : Value) := (i.val+4)%8
def next (d : Bool) (i : Value) : Value := ⟨(i.val+d.toNat)%8,Nat.mod_lt _ (by decide)⟩
def routeIn (i : Value) : Value := [0,4,7,1,3,2,6,5][count i]!
def beforeGate := decode 378 0x257919ef69b6d1d32ca43e5a304d74491776ea2132c9f795922cf48366b1c3cbaae06de4eb9959f6eecacb2fdea8d5546ab5a2074ca6fca27b93e551bd297b95c73f31059
def afterGate := decode 389 0x38f79dda89ee3cc9829538cb9971ae6f1c3a0a5ae2c26490cc3a71f56950ca717178e63acb1e8bd334ad92f1869c8df512f3cb035e85fed58559a87fde00ec40412aa3ff757fd6
set_option maxRecDepth 14000
set_option maxHeartbeats 25000000
theorem beforeCost : cost beforeGate=378 := by decide +kernel
theorem afterCost : cost afterGate=389 := by decide +kernel
theorem beforeAction (i : Value) :
    apply beforeGate (entry (arrive (label i)))=entry (routeIn i) := by decide +revert +kernel
theorem afterAction (i : Value) (v : Bool) :
    apply afterGate (entry (target (routeIn i) v))=entry (next v i) := by decide +revert +kernel

def endTape (y : Row) := load afterGate y
def outlet (o : Op) (y : Row) := gate o (endTape y)
def stage (o : Op) (y : Row) := load beforeGate (outlet o y)
def last (o : Op) (y : Row) := batch land (stage o y)
def circuit (o : Op) (y : Row) := Launch (arm 5752 (last o y))
def Round (x : Row) (i : Value) (o : Op) (y : Row) := Packet x (circuit o y) i
def mouth (x : Row) := view (run x 64389) 2376

variable {x y : Row} {i : Value} {o : Op} {c v : Bool}

theorem Round.signal (g : Round x i o y) :
    Launched (start x) 5752 (label i) (last o y) := by
  obtain ⟨a,b⟩ := launch (y:=arm 5752 (last o y)) g
  exact ⟨by decide,a,b⟩

theorem Round.arrival (g : Round x i o y) :
    Packet (view (run x 59241) 4752) (stage o y) (arrive (label i)) := by
  have v : Packet (frame (port (start x) 5752) 7) (stage o y) (arrive (label i)) :=
    landed (y:=stage o y) ⟨g.signal.receive.1,g.signal.receive.2⟩
  have e : frame (port (start x) 5752) 7=view (run x 59241) 4752 := by
    funext j
    rw [frame,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at v

theorem Round.sent (g : Round x i o y) :
    Packet (view (run x 64155) 2484) (outlet o y) (routeIn i) := by
  have h := Held.step (a:=beforeGate) (y:=outlet o y) g.arrival
  rw [beforeCost,beforeAction] at h
  have e : frame (view (run x 59241) 4752) 378=view (run x 64155) 2484 := by
    funext j;rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at h

theorem Round.contact (g : Round x i o y) :
    Contact (mouth x) (endTape y) (routeIn i) o := by
  have h := emit (v:=o) (y:=endTape y) g.sent
  have e : frame (view (run x 64155) 2484) 18=mouth x := by
    funext j;rw [frame,mouth,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at h

theorem Round.pin (g : Round x i o y) : run x 64389 2371=o :=
  g.contact.pins.1

theorem Round.landing (g : Round x i o y) (v : Bool) :
    Packet (view (run (replace (run x 64389) 2371 v) 91) 2334)
      (endTape y) (target (routeIn i) v) := by
  have a := (g.contact.set v).read
  have e : replace (mouth x) (-5) v=view (replace (run x 64389) 2371 v) 2376 := by
    funext j
    simp only [replace,mouth,view,show (2376:Int)+j=2371 ↔ j= -5 by omega]
  have z (w : Row) : frame (view w 2376) 7=view (run w 91) 2334 := by
    funext j;rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rwa [e,z] at a

theorem Round.write (g : Round x i o y) (v : Bool) :
    Packet (run (replace (run x 64389) 2371 v) 5148) y (next v i) := by
  have a := Held.step (a:=afterGate) (y:=y) (g.landing v)
  rw [afterCost,afterAction] at a
  have e (w : Row) : frame (view (run w 91) 2334) 389=run w 5148 := by
    funext j;rw [frame,Fir.view_run,←run_add,view]
    congr 1 <;> omega
  rwa [e] at a

theorem Round.identity (g : Round x i o y) :
    replace (run x 64389) 2371 o=run x 64389 := by
  funext j
  rw [replace,←g.pin]
  split
  · rename_i e;rw [e]
  rfl

theorem Round.returns (g : Round x i o y) :
    Packet (run x period) y (next o i) := by
  have a := g.write o
  rwa [g.identity,←run_add] at a

theorem Round.landed (g : Round x i o y) :
    Packet (view (run x 64480) 2334) (endTape y) (target (routeIn i) o) := by
  have a := g.landing o
  rwa [g.identity,←run_add] at a

end Rule30.HiddenTile.Holly.Home.Tally
