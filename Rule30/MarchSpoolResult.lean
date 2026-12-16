import Rule30.MarchSpoolBoard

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

/-! The diagnostic convention uses the unmodified prefix up to
the edit, then ordinary evolution from the flipped row. This exact
trace also occurs on the second unedited board at cell zero. -/

open ForwardLoom.Braid (view_run)
variable {r : Nat}

def splice (z : Row) (n i t : Nat) :=
  if t<26*i then run z t (ear (steps n))
  else run (Fifo.edit z i) (t-26*i) (ear (steps n))

theorem spliceExact (s v : Bool) (h : r+2≤n) (second : Bool) (t : Nat) :
    run (dock n (switched n s v r second)) t 0=
      splice (row n s v) n (port r second) t := by
  have l : port r second≤steps n := by
    unfold port steps slot;split <;> omega
  rw [dock,view_run,view,Int.add_zero,splice]
  split
  · rw [(otherRun s v h second).startup (by omega),(baseline n s v).startup (by omega)]
  rename_i e
  have u : t=26*(port r second)+(t-26*(port r second)) := by omega
  conv => lhs;rw [u,run_add,switched,(fitted ..).1]

theorem opposite (s v : Bool) (h : r+2≤n) (second : Bool) :
    Outcome (dock n (row n s v)) (steps n) (v ^^ s) ∧
    Outcome (dock n (switched n s v r second)) (steps n) (!(v ^^ s)) := by
  refine ⟨result (baseline ..),?_⟩
  rw [show (!(v ^^ s))=((!v) ^^ s) by cases s <;> cases v <;> rfl]
  exact result (otherRun s v h second)

theorem intervention (s v : Bool) (h : r+2≤n) (second : Bool) :
    (∃t,pulse (dock n (switched n s v r second)) 0 t) ↔
      ¬∃t,pulse (dock n (row n s v)) 0 t := by
  have g := opposite s v h second
  rw [iffHigh g.1,iffHigh g.2]
  cases v <;> cases s <;> decide

end Rule30.MovingReel.March.Spool
