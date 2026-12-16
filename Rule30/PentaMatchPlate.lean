import Rule30.PentaMatchDirect
import Rule30.FlareInverterChainShield

/-! One fixed west for both inputs. The contact, source preservation
and halting trace are unconditional. The negative trace requires one
explicit shield checkpoint, replayed separately in flare_three.py. -/
namespace Rule30.Penta.Match.Plate
open Rotor.Front.Pair.Compass
open Queue (Panel)
open Queue.Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 800000

open Queue.Flare



/-- Fix the western plate once. Only the unmodified source suffix varies. -/
def row (b : Bool) := Inverter.Chain.install (raw false) (raw b) 97120 97081 3

theorem west (b c : Bool) (j : Int) (h : j<3011029) : row b j=row c j := by
  apply Inverter.Chain.common
  rwa [show Inverter.Chain.start 97120 3=3011029 by decide +kernel]

theorem suffix (b : Bool) (j : Int) (h : 3011029≤j) :
    row b j=raw b (j-3011068) := by
  rw [row,Inverter.Chain.install,
    show Inverter.Chain.start 97120 3=3011029 by decide +kernel,if_neg (by omega),
    show Inverter.Chain.shift 97120 97081 3=3011068 by decide +kernel]

theorem contact (b : Bool) : run (row b) 97120 3108149=b := by
  rw [row,←show Inverter.Chain.place 97120 3=3108149 by decide +kernel,
    Inverter.Chain.actual,same]

theorem preserved (b : Bool) (i : Fin 4) :
    run (row b) (epoch b i.val) (site b i.val+Inverter.Chain.shift 97120 97081 3)=
      (tape b i.val).head?.getD false := by
  rw [row,Inverter.Chain.retained]
  · exact sample b i
  have : dist i.val≤39 := (show ∀j : Fin 4,dist j.val≤39 by decide) i
  unfold site;omega

theorem writes (b : Bool) (i : Fin 2) :
    run (row b) 64352 (-↑(dist (2+i.val))+64352+Inverter.Chain.shift 97120 97081 3)=
      value b (2+i.val) := by
  have a : dist (2+i.val)≤39 :=
    (show ∀j : Fin 2,dist (2+j.val)≤39 by decide) i
  rw [row,Inverter.Chain.retained _ _ _ _ _ _ _ (by omega),actual]
  have f := Veil.measured q 2 (phase b) 2 2 i.val (by decide) i.isLt
  let j : Fin 4 := ⟨2+i.val,by omega⟩
  have g : Veil.mask q 2 (phase b) (2+i.val)=value b (2+i.val) := masks b j
  have t : q.tap (Veil.rank (2+i.val))= -↑(dist (2+i.val)) := taps j
  rw [g,Veil.key_literal,t,stepSize,show 32*Veil.due 2 2 2=64352 by decide +kernel] at f
  exact f

theorem high (u : Nat) : Column.Heartbeat.breaks (row false) u ↔ 6313412=u := by
  rw [row,Inverter.Chain.reference,Inverter.Chain.heard,same,
    show Inverter.Chain.due 97120 3=6313412 by decide +kernel]
  exact and_iff_right (by decide)

theorem stop : Column.detects (row false) := by
  rw [row,Inverter.Chain.reference,Inverter.Chain.detects,same]
  decide

theorem sensitive : ¬Column.detects
    (run (DoubleRelay.Bobbin.Track.Quiet.Beam.veto (row false) 97120 3108149) 3) := by
  have g := Inverter.Chain.flipped (raw false) 97120 97081 3
  rw [Inverter.Chain.changed,←Inverter.Chain.reference,
    show Inverter.Chain.place 97120 3=3108149 by decide +kernel] at g
  exact fun h => g.mp h stop

end Rule30.Penta.Match.Plate
