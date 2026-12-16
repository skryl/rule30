import Rule30.MarchSpoolLatch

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

/-! A causal comparison on two ordinary rows. One generated
operand differs at an arbitrary interior read. After at least two
more shifts their final alarms are opposite. -/

variable {v : Bool} {r : Nat} {second : Bool}

def dock (n : Nat) (z : Row) := view z (ear (steps n))

def Exterior (n : Nat) (z : Row) :=
  (∀j : Int,j < 156*↑(steps n)+17 → z j=bit (235+j)) ∧
  (∀j : Int,24-ear (steps n)≤j → z j=false)

theorem layout (h : Route z (steps n) a) (g : ∀j : Int,24≤j → z j=false) :
    Exterior n (dock n z) := by
  constructor
  · intro j l
    rw [dock,view,h.1 _ (by unfold ear;omega)]
    exact Rotor.Front.Pair.Compass.Queue.Flare.same (by unfold ear;omega)
  intro j l
  exact g _ (by omega)

theorem flanks (f : Gates) (n : Nat) (s a b : Bool) :
    Exterior n (board f n s a b) :=
  layout (route ..) (Fifo.blank _ _ _)

theorem literal (f : Gates) (n : Nat) (s a b : Bool) :
    board f n s a b (12-ear (steps n))=a ∧ board f n s a b (11-ear (steps n))=b := by
  simp only [board,view,show ear (steps n)+(12-ear (steps n))=12 by omega,
    show ear (steps n)+(11-ear (steps n))=11 by omega]
  exact Fifo.literal _ _ _

theorem control (f : Gates) (n : Nat) (s a b c d : Bool) (j : Int)
    (l : j≠11-ear (steps n)) (h : j≠12-ear (steps n)) :
    board f n s a b j=board f n s c d j :=
  Fifo.independent _ _ _ _ _ (ear (steps n)+j) (by omega) (by omega)

theorem baseline (n : Nat) (s v : Bool) :
    Route (row n s v) (steps n) (v ^^ s) :=
  finish (steady v (Nat.le_refl n))

theorem otherRun (s v : Bool) (h : r+2≤n) (second : Bool) :
    Route (switched n s v r second) (steps n) ((!v) ^^ s) :=
  finish (stays s v h (Nat.le_refl n) second)

theorem unchanged (n : Nat) (s v : Bool) (r : Nat) (second : Bool)
    (j : Int) (e : 0≤j) : switched n s v r second j=row n s v j := by
  exact (fitted _ (port r second)).2 0 (by omega) j (by
    unfold position port slot;split <;> omega)

theorem backgrounds (s v : Bool) (h : r+2≤n) (second : Bool) :
    Exterior n (dock n (switched n s v r second)) := by
  apply layout (otherRun _ _ h _)
  intro j l
  rw [unchanged _ _ _ _ _ j (by omega)]
  exact Fifo.blank _ _ _ j l

end Rule30.MovingReel.March.Spool
