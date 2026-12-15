import Rule30.HiddenTileHollyHubGate

/-! One complete station period. The flight arrives at the usual tick
59241. Its remaining 792 commands bring the two pending bits and
one new admission to the original three sites. -/
namespace Rule30.HiddenTile.Holly.Home.Hub
open Recurrent (frame frame_add)
open Fir (view)


def endTape (y : Row) := load afterGate y
def outlet (o : Op) (y : Row) :=
  batch (sender o.mask) (batch spins (endTape y))
def stage (o : Op) (y : Row) := load (beforeGate o.carry) (outlet o y)
def last (o : Op) (y : Row) := batch land (stage o y)
def circuit (o : Op) (y : Row) := Launch (arm 5752 (last o y))
def Round (x : Row) (i : Value) (o : Op) (y : Row) := Packet x (circuit o y) i
def mouth (x : Row) := view (run x 62231) 3372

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
    Held (view (run x 62218) 3378) (outlet o y) (routeIn o.carry i) := by
  have h := Held.step (a:=beforeGate o.carry) (y:=outlet o y) g.arrival
  rw [beforeCost,beforeAction] at h
  have e : frame (view (run x 59241) 4752) 229=view (run x 62218) 3378 := by
    funext j;rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at h

theorem Round.contact (g : Round x i o y) :
    Contact (mouth x) (endTape y) o.carry i (item o i) := by
  have h := emit (d:=o.mask) (c:=o.carry) (i:=i) (y:=endTape y) g.sent
  have e : frame (view (run x 62218) 3378) 1=mouth x := by
    funext j;rw [frame,mouth,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [e] at h
  exact h

theorem Round.pin (g : Round x i o y) : run x 62231 3372=item o i := g.contact.pin

theorem discharge (h : Contact (view x 3372) (endTape y) c i v) :
    Packet (run x 7306) y (shift i v) := by
  have a := Held.step (a:=afterGate) (y:=y) h.read
  rw [afterCost,afterAction,←frame_add] at a
  have e : frame (view x 3372) (10+552)=run x 7306 := by
    funext j;rw [frame,Fir.view_run,view]
    congr 1 <;> omega
  rwa [e] at a

theorem Round.returns (g : Round x i o y) :
    Packet (run x period) y (next o i) := by
  rw [show period=62231+7306 by decide,run_add]
  exact discharge g.contact

theorem Round.write (g : Round x i o y) (v : Bool) :
    Packet (run (replace (run x 62231) 3372 v) 7306) y (shift i v) := by
  have h := g.contact.load v
  have e : replace (mouth x) 0 v=view (replace (run x 62231) 3372 v) 3372 := by
    funext j
    rw [replace,mouth,view,view,replace]
    simp only [show (3372:Int)+j=3372 ↔ j=0 by omega]
  rw [e] at h
  exact discharge h

end Rule30.HiddenTile.Holly.Home.Hub
