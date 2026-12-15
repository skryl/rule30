import Rule30.HiddenTileHollyToggleKeys

/-! One complete station period. The flight arrives at the usual tick
59241. Its remaining 792 commands bring the two waiting bits and
one new admission to the original three sites. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle
open Recurrent (frame frame_add)
open Fir (view)
open Hub (shift replace)


def endTape (y : Row) := load afterGate y
def outlet (y : Row) := gate (endTape y)
def stage (o : Op) (y : Row) := load (beforeGate o) (outlet y)
def last (o : Op) (y : Row) := batch land (stage o y)
def circuit (o : Op) (y : Row) := Launch (arm 5752 (last o y))
def Round (x : Row) (i : Value) (o : Op) (y : Row) := Packet x (circuit o y) i
def mouth (x : Row) := view (run x 66987) 1182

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
    Packet (view (run x 66846) 1242) (outlet y) (routeIn o i) := by
  have h := Held.step (a:=beforeGate o) (y:=outlet y) g.arrival
  rw [beforeCost,beforeAction] at h
  have e : frame (view (run x 59241) 4752) 585=view (run x 66846) 1242 := by
    funext j;rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at h

theorem Round.contact (g : Round x i o y) :
    Contact (mouth x) (endTape y) (routeIn o i) := by
  have h := emit (y:=endTape y) g.sent
  have e : view (run (view (run x 66846) 1242) 141) (-60)=mouth x := by
    funext j;rw [mouth,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at h

theorem Round.pin (g : Round x i o y) : run x 66987 1184=o i :=
  g.contact.pin.trans (atPin o i)

theorem Round.landing (g : Round x i o y) (v : Bool) :
    Packet (view (run (replace (run x 66987) 1184 v) 93) 1134)
      (endTape y) (target (routeIn o i) v) := by
  have a := g.contact.read v
  have e : replace (mouth x) 2 v=view (replace (run x 66987) 1184 v) 1182 := by
    funext j
    simp only [replace,mouth,view,show (1182:Int)+j=1184 ↔ j=2 by omega]
  have z (w : Row) : view (run (view w 1182) 93) (-48)=view (run w 93) 1134 := by
    funext j;rw [Fir.view_run,view,view,view]
    congr 1 <;> omega
  rwa [e,z] at a

theorem Round.write (g : Round x i o y) (v : Bool) :
    Packet (run (replace (run x 66987) 1184 v) 2550) y (shift i v) := by
  have a := Held.step (a:=afterGate) (y:=y) (g.landing v)
  rw [afterCost,afterAction] at a
  have e (w : Row) : frame (view (run w 93) 1134) 189=run w 2550 := by
    funext j;rw [frame,Fir.view_run,←run_add,view]
    congr 1 <;> omega
  rwa [e] at a

theorem Round.identity (g : Round x i o y) :
    replace (run x 66987) 1184 (o i)=run x 66987 := by
  funext j
  rw [replace,←g.pin]
  split
  · rename_i e;rw [e]
  rfl

theorem Round.returns (g : Round x i o y) :
    Packet (run x period) y (next o i) := by
  have a := g.write (o i)
  rwa [g.identity,←run_add] at a

theorem Round.landed (g : Round x i o y) :
    Packet (view (run x 67080) 1134) (endTape y) (target (routeIn o i) (o i)) := by
  have a := g.landing (o i)
  rwa [g.identity,←run_add] at a

end Rule30.HiddenTile.Holly.Home.Toggle
