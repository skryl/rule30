import Rule30.CouplerCorridorSocket
import Rule30.Pulse

/-! An unconditional witness on either arm at each depth.
The natural delivery rows differ at exactly the data pin.
The two earlier fitted strips can differ. -/
namespace Rule30.Coupler.Corridor.Terminal
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Center (word_bit driven)
open Center.Reverse (word crop short)
open Center.Masks (word_next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option Elab.async false

variable {x : Row} {a : Int} {m t n : Nat} {b : Bool}

open Column.Heartbeat (intact breaks)
open Queue.Tower.Sentry.Canal.Latch (fitted)

def pulse (D : Nat) (b : Bool) : Row := fun i => if i=ray D then b else false
def board (D : Nat) (b : Bool) := socket (pulse D b) D

variable (D : Nat) (b : Bool)

theorem dark : Rule30.Pulse.Blank (pulse D b) (ray D) :=
  fun _ h => if_neg (by omega)

theorem bitAt : data (pulse D b) D=b := by
  have q := Rule30.Pulse.fixed (dark D b) (length D)
  rw [Rule30.Pulse.cell,show ray D+↑(length D)=pin D by unfold ray;omega] at q
  exact q.trans (if_pos rfl)

theorem clear : guarded (pulse D b) D := by
  intro i _
  have a := Rule30.Pulse.front (dark D b) (length D) (ray D+1+↑i) (by omega)
  rwa [Rule30.Pulse.cell,show ray D+1+↑i+↑(length D)=pin D+1+↑i by unfold ray;omega] at a

theorem offer : Offered (lower (pulse D b) D) D b := by
  have a := offered (clear D b)
  rwa [bitAt] at a

theorem delivered : run (board D b) (length D) (pin D)=b :=
  (offer D b).read

theorem onePin (i : Int) (h : i≠pin D) :
    run (board D b) (length D) i=run (board D (!b)) (length D) i := by
  by_cases l : i<pin D
  · have w (b : Bool) :
        run (board D b) (length D) i=run (board D false) (length D) i := by
      rw [board,socket,(reaches ..).1,board,socket,(reaches ..).1,goal,goal]
      split
      · rfl
      split
      · rfl
      rw [lower,lower,(fitted ..).1,(fitted ..).1]
      exact (if_pos (by omega : i≤pin D-1)).trans (if_pos (by omega : i≤pin D-1)).symm
    exact (w _).trans (w _).symm
  have w (b : Bool) : run (board D b) (length D) i=false := by
    have u := Rule30.Pulse.front (dark D b) (length D) (i-↑(length D)) (by unfold ray;omega)
    rw [Rule30.Pulse.cell,Int.sub_add_cancel] at u
    rw [board,retained _ _ _ _ (by unfold ray;omega),u]
  exact (w _).trans (w _).symm

theorem switched :
    Copy.flip (run (board D b) (length D)) (pin D)=run (board D (!b)) (length D) := by
  funext i
  by_cases h : i=pin D
  · subst i
    rw [Copy.flip,if_pos rfl,delivered,delivered]
  rw [Copy.flip,if_neg h,onePin _ _ _ h]

theorem witnesses (v : 0<D) :
    breaks (board D false) (605*D+171) ∧ intact (board D true) :=
  ⟨(offer D false).first v,((offer D true).quiet v).1⟩

end Rule30.Coupler.Corridor.Terminal
