import Rule30.PentaTollEastSignal
import Rule30.PentaTollEastInstall
import Rule30.PentaTollSlot

namespace Rule30.Penta.Toll.East
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! A drop-in receiver with the same duration, displacement
and western consumption as an ordinary Toll turn. -/

open HiddenTile.Holly.Home (Launch start period)
open Routing.Op (Pins)

def flight (direct : Bool) (y : Row) := Launch (arm 5752 (Holly.batch (paths direct) y))
def circuit (direct : Bool) (q : Slot) (y : Row) := q.load (Toll.gate (flight direct y))

def pin (x : Row) : Bool :=
  run x 69106 168 && (run x 69106 169 || run x 69106 170)

def answer (a : State) (b : Bool) : State :=
  [3,4,if b then 2 else 0,1,4][a.val]!

def emit (direct b : Bool) : State :=
  if direct then (if b then 4 else 3) else (if b then 2 else 0)

def output (direct : Bool) (a : State) (b : Bool) : State :=
  if direct then (if a=2 then emit true b else 4) else answer a b

theorem table (direct : Bool) (a : State) (b : Bool) :
    packetFor direct (choose a b)=output direct a b :=
  by decide +revert +kernel

variable {direct : Bool} {x y : Row} {a b : State} {q : Slot}

theorem installed (c : Carries q a b) (h : Held x (circuit direct q y) a) :
    Loaded (start (drift x 10270 (-4740))) 5752 b (Holly.batch (paths direct) y) := by
  have v := egress (y:=flight direct y) (c h)
  rw [more] at v
  obtain ⟨u,z⟩ := Holly.Home.launch (y:=arm 5752 (Holly.batch (paths direct) y)) v
  exact ⟨by decide,u,z⟩

theorem address (x : Row) :
    sample (start (drift x 10270 (-4740))) 5752=drift x 69106 (-260) := by
  funext j
  rw [sample,start,drift,Fir.view,Ruler.frame,Fir.view_run,←run_add,Fir.view_run,←run_add,
    Fir.view,Fir.view,drift,Fir.view,Holly.Home.date,Holly.Home.rail]
  congr 1 <;> omega

theorem dock (x : Row) :
    Recurrent.frame (port (start (drift x 10270 (-4740))) 5752) 9=run x period := by
  funext j
  rw [Recurrent.frame,Holly.Home.port.actual,start,drift,Fir.view_run,←run_add,
    Fir.view_run,←run_add,Fir.view_run,←run_add,Fir.view,Fir.view,Fir.view,period]
  congr 1 <;> omega

theorem round (c : Carries q a b) (h : Held x (circuit direct q y) a) :
    Held (run x period) y (output direct b (pin x)) := by
  obtain ⟨l,v⟩ := receive (installed c h)
  have g := returnedPacket (direct:=direct) (y:=y) ⟨l,v⟩
  rw [dock,table,address] at g
  exact g

set_option maxRecDepth 450 in
theorem reading (c : Carries q a 2) (h : Held x (circuit direct q y) a) :
    run x 69106 166=false ∧ run x 69106 167=true ∧
    run x 69108 168=pin x ∧ Held (run x period) y (emit direct (pin x)) := by
  have p := set (installed c h)
  rw [address] at p
  have u := p.waited
  have f : label (choose 2 (mouth (drift x 69106 (-260))))=0 := identity 2 _
  rw [f,show wait 0=0 by rfl,Ruler.origin] at u
  have v := (first u f (p.2.2 f)).2
  have r := p.1.2
  rw [f,show wait 0=0 by rfl,Ruler.origin] at r
  have d := round c h
  rw [show ∀v b:Bool,output v 2 b=emit v b by decide +kernel] at d
  have v' : Ruler.frame (drift x 69106 (-260)) 2 426=run x 69108 168 := by
    rw [Ruler.frame,drift,Fir.view_run,←run_add,Fir.view];rfl
  exact ⟨r 0 (by decide),r 1 (by decide),v'.symm.trans v,d⟩

end Rule30.Penta.Toll.East
