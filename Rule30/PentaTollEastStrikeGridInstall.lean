import Rule30.PentaTollEastStrikeGridSignal

namespace Rule30.Penta.Toll.East.StrikeGrid
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650
open HiddenTile.Holly.Home (batchSame loadSame)
open Meter (spins spinCost spinApply)
open Routing.Op (Pins)
open StrikePort (Digit Register)

/-! One periodic west, one stationary head, a finite eastern
input and then a blank tail. The coincidence is unstrobbed. -/

open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines Determined)

def encoding (n k : Nat) : Encoding :=
  let base := fun m => Diagonal.Packets.Spatial.encode (row []) n k (8+m) row
  {base 0 with data := fun w => (base w.length).data w}

def install := encoding 524288 1048576

theorem determined : Determined (row []) (-1-↑(524288:Nat)) 1048576 := by
  apply determines (d:=524288) (s:=0) (t:=524288) (by omega) (by omega)
  intro j l
  have a := (runs (seed []) 1).base (j+↑(524288:Nat)) (by omega)
  have b := (seed []).base (j+↑(524288:Nat)) (by omega)
  rw [right,right,run,Int.natCast_zero,Int.add_zero]
  exact a.trans b.symm

theorem encoded {n k : Nat} (h : Determined (row []) (-1-↑n) k)
    (u : List Bool) : (encoding n k).row u=row u := by
  apply h.encoded (m:=8+u.length) (f:=row)
  · intro j l
    rw [row,row,if_pos l,if_pos l]
  intro j l
  rw [row,if_neg (by omega),if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem built (u : List Bool) : install.row u=row u := encoded determined u

theorem readings {x : Row} (h : Two.Feedback.Five.Held x supply 1) (k : Nat) :
    run x (524288*k+69537) 5=run x (524288*k+69108) 168 ∧
    run x (524288*k+69537) 4=(!run x (524288*k+69116) 165) ∧
    run x (524288*k+69556) (-8)=run x (524288*k+69108) 168 := by
  have p := (every h k).pin
  rw [←run_add,Nat.add_assoc] at p
  refine ⟨?_,?_,p⟩
  all_goals
    have b := runs h k
    have a := Duet.reading (x:=run x (524288*k)) (y:=path (finish supply))
      (Quartet.erased 1) ⟨b.base.trans assembled,b.data⟩
    rw [run_add,run_add]
  · exact a.1
  exact a.2

theorem unedited (u : List Bool) :
    let x := install.row u
    (∀k, Two.Feedback.Five.Held (run x (524288*k)) supply 1 ∧
      run x (524288*k+69537) 5=run x (524288*k+69108) 168 ∧
      run x (524288*k+69537) 4=(!run x (524288*k+69116) 165) ∧
      run x (524288*k+69556) (-8)=run x (524288*k+69108) 168) ∧
    ∀t, pair x t ↔ ∃k,t=524288*k+70515 ∧ run x (524288*k+69108) 168=true := by
  rw [built]
  exact ⟨fun k => ⟨runs (seed u) k,readings (seed u) k⟩,allTicks (seed u)⟩

end Rule30.Penta.Toll.East.StrikeGrid
