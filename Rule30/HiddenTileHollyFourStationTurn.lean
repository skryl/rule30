import Rule30.HiddenTileHollyFourStationOut

/-! A complete 69,537-tick stationary return. The four actual queue
slots appear at the same physical sites on every turn. The ring
performs its own admission and both routes have the same duration. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station
open Recurrent (frame frame_add)
open Fir (view)
open Hub (replace)

def endTape (op : Op) (y : Row) := load (afterGate op) y
def back (op : Op) (y : Row) := batch lastPart (endTape op y)
def outlet (op : Op) (y : Row) := supply (Ring.setup op (back op y))
def stage (op : Op) (y : Row) := load beforeGate (outlet op y)
def last (op : Op) (y : Row) := batch land (stage op y)
def circuit (op : Op) (y : Row) := Launch (arm 5752 (last op y))
def Round (x : Row) (i : Value) (op : Op) (y : Row) := Packet x (circuit op y) i
def mount (x : Row) := view (run x 64012) 2550
def patch (x : Row) := replace (run x 64012) 2571 (!run x 64012 2571)

variable {x y : Row} {i : Value} {op : Op}

theorem Round.signal (g : Round x i op y) :
    Launched (start x) 5752 (label i) (last op y) := by
  obtain ⟨a,b⟩ := launch (y:=arm 5752 (last op y)) g
  exact ⟨by decide,a,b⟩

theorem Round.arrival (g : Round x i op y) :
    Packet (view (run x 59241) 4752) (stage op y) (arrive (label i)) := by
  have v : Packet (frame (port (start x) 5752) 7) (stage op y) (arrive (label i)) :=
    landed (y:=stage op y) ⟨g.signal.receive.1,g.signal.receive.2⟩
  have e : frame (port (start x) 5752) 7=view (run x 59241) 4752 := by
    funext j
    rw [frame,port.actual,start,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  rwa [e] at v

theorem Round.sent (g : Round x i op y) :
    Packet (view (run x 63141) 2952) (outlet op y) (routeIn i) := by
  have h := Held.step (a:=beforeGate) (y:=outlet op y) g.arrival
  rw [beforeCost,beforeAction] at h
  have e : frame (view (run x 59241) 4752) 300=view (run x 63141) 2952 := by
    funext j;rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at h

theorem Round.ring (g : Round x i op y) :
    Ring.Stored (mount x) (Ring.setup op (back op y)) (items i) := by
  have a := deliver (i:=i) (y:=Ring.setup op (back op y)) g.sent
  have e : frame (view (run x 63141) 2952) 67=mount x := by
    funext j;rw [frame,mount,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at a

theorem Round.written (g : Round x i op y) :
    Ring.Stored (frame (mount x) (Ring.cost op)) (back op y) (items (next op i)) := by
  have a := Ring.transfer (op:=op) (y:=back op y) g.ring
  rwa [(routed op i).1] at a

theorem Round.exit (g : Round x i op y) :
    Packet (frame (mount x) (Ring.cost op+28)) (endTape op y) (routeOut (next op i)) := by
  rw [frame_add]
  exact emit (routed op i).2 g.written

theorem finish (h : Packet (frame (view x 2550) (Ring.cost op+28))
    (endTape op y) (routeOut i)) : Packet (run x 5525) y i := by
  have a := Held.step (a:=afterGate op) (y:=y) h
  rw [afterAction,←frame_add,total] at a
  have e : frame (view x 2550) 425=run x 5525 := by
    funext j;rw [frame,Fir.view_run,view]
    congr 1 <;> omega
  rwa [e] at a

theorem Round.returns (g : Round x i op y) :
    Packet (run x period) y (next op i) := by
  have z := finish (x:=run x 64012) (i:=next op i) (op:=op) (y:=y) g.exit
  rwa [←run_add] at z

theorem Round.altered (g : Round x i op y) :
    Packet (run (patch x) 5525) y (next op (edited i)) := by
  have a := Ring.switched (op:=op) (y:=back op y) g.ring
  have e : switch (mount x)=view (patch x) 2550 := by
    funext j
    simp only [switch,patch,mount,view,replace,
      show (2550:Int)+21=2571 by decide,show (2550:Int)+j=2571 ↔ j=21 by omega]
  rw [e,adjusted,(routed op (edited i)).1] at a
  apply finish (op:=op)
  rw [frame_add]
  exact emit (routed op (edited i)).2 a

def exitTime (op : Op) := 64012+13*(Ring.cost op+28)
def exitPlace (op : Op) : Int := 2550-6*↑(Ring.cost op+28)

theorem Round.landed (g : Round x i op y) :
    Packet (view (run x (exitTime op)) (exitPlace op)) (endTape op y)
      (routeOut (next op i)) := by
  have e : frame (mount x) (Ring.cost op+28)=
      view (run x (exitTime op)) (exitPlace op) := by
    funext j;rw [frame,mount,Fir.view_run,←run_add,view,view,exitPlace,exitTime]
    rw [show (2550:Int)+(j-6*↑(Ring.cost op+28))=2550-6*↑(Ring.cost op+28)+j by omega]
  rw [←e];exact g.exit

end Rule30.HiddenTile.Holly.Home.Four.Station
