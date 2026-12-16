import Rule30.CyclicScanHornTrigger

/-! For b=true the first turn of every stored visit lands a ten-cell packet. Even the short phase zero has its two extra high sites fixed. This permits either direction of a one-site edit. -/
namespace Rule30.CyclicScan.Horn.Refeed
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
set_option Elab.async false

open HiddenTile
open HiddenTile.Ivy.Bud (Stored check)
open Recurrent (frame)
open Fir (view)

def box (a : Bool) : Nat := if a then 643 else 515
def portPhase (a : Bool) : Phase := if a then 0 else 3
def sourcePhase (a : Bool) : Phase := if a then 2 else 5

private def course : Two.Feedback.Control.Dense.Steps :=
  [(28,"33331"),(27,"33313"),(29,"31333"),(29,"13333"),(27,"33331")]

set_option maxRecDepth 5000
set_option maxHeartbeats 600000

private theorem extension : check 10 643 land course 24 (message 2)=true := by decide +kernel

variable {x y : Row} {a : Bool}

theorem strong (g : Stored x (batch land y) 24 (message (sourcePhase a))) :
    Stored (frame x 5) y 10 (box a) := by
  cases a
  · exact landed (i:=5) g
  exact Holly.route incoming g extension

theorem contact (g : Held x (turn (opcode 5) y) (register a true)) :
    Stored (run x period) y 10 (box a) := by
  let z := frame x 5
  have r : Flight false z 1031 (sourcePhase a) y := by
    have h := Held.step (a:=(opcode 5).pre) (y:=issue false 1031 y) g
    refine ⟨by decide,?_⟩
    cases a <;> exact h
  have u := r.launching.receive
  have q := strong (x:=port (Home.Nine.start z) 1031) (y:=y) (a:=a) ⟨u.1,u.2⟩
  have e : frame (port (Home.Nine.start z) 1031) 5=run x period := by
    have k : z=view (run x (13*5)) (-6*5) := by
      funext j
      rw [show z=frame x 5 by rfl,frame,view]
      congr 1 <;> omega
    funext j
    rw [frame,port.actual,Home.Nine.start,k,Fir.view_run,←run_add,Fir.view_run,←run_add,
      Fir.view_run,←run_add,view,view,view]
    unfold period
    congr 1 <;> omega
  rwa [e] at q

end Rule30.CyclicScan.Horn.Refeed
