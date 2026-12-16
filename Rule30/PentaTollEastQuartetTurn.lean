import Rule30.PentaTollEastQuartetInstall
import Rule30.PentaTollEastQuartetLand

namespace Rule30.Penta.Toll.East.Quartet
open HiddenTile
open HiddenTile.Holly.Home (wait cover size sample Contact port)
open Two.Feedback.Five (State Held packet)
open Plan.Packed (join)
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 650

/-! A physical Toll turn. The same 69537-tick budget sends
the old register to the immediate front, consumes a raw
digit, and writes two literal result sites at the head. -/

open HiddenTile.Holly.Home (Launch start period)

def flight (y : Row) := Launch (arm 5752 (Holly.batch keys y))
def circuit (q : Slot) (y : Row) := q.load (Toll.gate (flight y))
def sensor (x : Row) := decode (run x 69108 168) (run x 69108 169) (run x 69108 170)

variable {x y : Row} {a : Register} {q : Slot}

theorem installed (c : Carries q a 2) (h : Held x (circuit q y) a) :
    Loaded (Holly.Home.start (drift x 10270 (-4740))) 5752 (Holly.batch keys y) := by
  have v := egress (y:=flight y) (c h)
  rw [more] at v
  obtain ⟨u,z⟩ := Holly.Home.launch (y:=arm 5752 (Holly.batch keys y)) v
  exact ⟨by decide,u,z⟩

theorem atHead (x : Row) : input (drift x 69106 (-260))=sensor x := by
  rw [raw,sensor]
  simp only [Ruler.frame,drift,Fir.view_run,←run_add,Fir.view]
  rfl

theorem round (c : Carries q a 2) (h : Held x (circuit q y) a) :
    Held (run x period) y (destination (sensor x)) := by
  obtain ⟨l,v⟩ := receive (installed c h)
  have g := land (y:=y) ⟨l,v⟩
  rw [East.dock,East.address,atHead] at g
  exact g

theorem digits (i : Digit) :
    (packet (destination i)).testBit 5=(destination i).val.testBit 0 ∧
    (packet (destination i)).testBit 4=(destination i).val.testBit 1 ∧
    (destination i).val=(i.val+3)%4 := by decide +revert +kernel

theorem twoBits {i : Digit} (h : Held x y (destination i)) :
    x 5=(destination i).val.testBit 0 ∧ x 4=(destination i).val.testBit 1 := by
  exact ⟨(h.data 5 (by decide)).symm.trans (digits i).1,
    (h.data 4 (by decide)).symm.trans (digits i).2.1⟩

theorem reading (c : Carries q a 2) (h : Held x (circuit q y) a) :
    run x 69106 166=false ∧ run x 69106 167=true ∧
    run x period 5=(destination (sensor x)).val.testBit 0 ∧
    run x period 4=(destination (sensor x)).val.testBit 1 := by
  have p := set (installed c h)
  rw [East.address] at p
  have v := Has.split (a:=face) (b:=2) (n:=426) (m:=2) p
  exact ⟨(v.2 0 (by decide)).symm,(v.2 1 (by decide)).symm,twoBits (round c h)⟩

end Rule30.Penta.Toll.East.Quartet
