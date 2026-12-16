import Rule30.MarchSpoolAlarm
import Rule30.MovingReelMarchFifoLatch

namespace Rule30.MovingReel.March.Spool
open Drive (Command Program boot finite)
open Fifo (Gates stream slot first pair front script seed)
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open QueueVeto.FuseLine (First pulse)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Vault (ear report release stored target Route)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {p : Program} {z : Row} {a b s : Bool} {i n k : Nat} {f : Gates}

/-! A second ordinary initial row realizes an isolated change to an
emitted operand. It preserves all earlier moving records. -/

open Quick.Seven.Library.Steer.Back (repair restore)
open ForwardLoom.Braid (view_run)

def patch (z : Row) (k : Nat) :=
  repair z (26*k) (position k+12) (Fifo.edit z k)

theorem fitted (z : Row) (k : Nat) :
    run (patch z k) (26*k)=Fifo.edit z k ∧
    ∀u≤26*k,∀j>position k+12-↑(26*k:Nat)+↑u,run (patch z k) u j=run z u j := by
  apply restore
  intro j l
  rw [Fifo.edit,if_neg (by omega)]

theorem prior (z : Row) (l : i<k) (j : Int) (h : 0≤j) :
    station (patch z k) i j=station z i j := by
  rw [station,station,view,view]
  exact (fitted z k).2 _ (by omega) _ (by unfold position;omega)

theorem meeting (z : Row) (k : Nat) : station (patch z k) k=Fifo.altered z k := by
  rw [station,(fitted z k).1];rfl

theorem compose (z : Row) (k i : Nat) : station (station z k) i=station z (k+i) := by
  funext j
  simp only [station,view_run,view,Nat.mul_add,run_add]
  congr 1
  unfold position;omega

theorem lift {x : Nat} (h : Cache.At (Drive.skip p k) (Fifo.altered z k) i 24 x) :
    Cache.At p (patch z k) (k+i) 24 x := by
  have d : Drive.skip (Drive.skip p k) i=Drive.skip p (k+i) := by
    funext j;simp [Drive.skip,Nat.add_assoc]
  have u := h.west
  have v := h.data
  rw [←meeting,compose,d] at u
  rw [←meeting,compose] at v
  exact ⟨u,v⟩

theorem changed (z : Row) (i : Nat) :
    Fifo.lane (patch z i) i=(!Fifo.lane z i) ∧
    ∀j : Int,j≠position i+12 → run (patch z i) (26*i) j=run z (26*i) j := by
  simp [Fifo.lane,(fitted z i).1,Fifo.edit]

end Rule30.MovingReel.March.Spool
