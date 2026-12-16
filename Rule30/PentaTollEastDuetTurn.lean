import Rule30.PentaTollEastDuetInstall
import Rule30.PentaTollEastDuetLand

namespace Rule30.Penta.Toll.East.Duet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8500

/-! A physical Toll turn. The same 69537-tick budget sends
the old register to the immediate front, consumes a raw
digit, and writes two literal result sites at the head. -/

open HiddenTile.Holly.Home (Launch start period)

def flight (y : Row) := Launch (arm 5752 (Holly.batch keys y))
def circuit (q : Slot) (y : Row) := q.load (Toll.gate (flight y))
def sensor (x : Row) := label (run x 69108 168) (run x 69116 165)

variable {x y : Row} {a : Register} {q : Slot}

theorem installed (c : Carries q a 2) (h : Held x (circuit q y) a) :
    Loaded (Holly.Home.start (drift x 10270 (-4740))) 5752 (Holly.batch keys y) := by
  have v := egress (y:=flight y) (c h)
  rw [more] at v
  obtain ⟨u,z⟩ := Holly.Home.launch (y:=arm 5752 (Holly.batch keys y)) v
  exact ⟨by decide,u,z⟩

theorem atHead (x : Row) : input (drift x 69106 (-260))=sensor x := by
  rw [input,first,second,sensor]
  simp only [Ruler.frame,drift,Fir.view_run,←run_add,Fir.view]
  rfl

theorem round (c : Carries q a 2) (h : Held x (circuit q y) a) :
    Held (run x period) y (destination (sensor x)) := by
  obtain ⟨l,v⟩ := receive (installed c h)
  have g := land (y:=y) ⟨l,v⟩
  rw [East.dock,East.address,atHead] at g
  exact g

theorem digits (g b : Bool) :
    (packet (destination (label g b))).testBit 5=g ∧
    (packet (destination (label g b))).testBit 4=(!b) :=
  by decide +revert +kernel

theorem reading (c : Carries q a 2) (h : Held x (circuit q y) a) :
    run x period 5=run x 69108 168 ∧ run x period 4=(!run x 69116 165) := by
  have v := round c h
  exact ⟨(v.data 5 (by decide)).symm.trans (digits _ _).1,
    (v.data 4 (by decide)).symm.trans (digits _ _).2⟩

theorem parallel (c : Carries q a 2) (h : Held x (circuit q y) a)
    (u : run x 69108 170≠run x 69108 171) :
    run x period 5=run x 69108 168 ∧ run x period 4=run x 69108 169 := by
  have p := set (installed c h)
  rw [East.address] at p
  have f := p.parallel
  simp only [second,Ruler.frame,drift,Fir.view_run,←run_add,Fir.view] at f
  have v : run x 69116 165=(!run x 69108 169) := f u
  rw [(reading c h).2,v,Bool.not_not]
  exact ⟨(reading c h).1,rfl⟩

end Rule30.Penta.Toll.East.Duet
