import Rule30.CompassQueueFlareMillVeto
import Rule30.CompassQueueFlareMillSocketRead

/-! A single bit in the two-sided Flare medium. The same moving
read port is used for all inputs. No change during the ordinary run. -/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
open Mill (base point Station Arrival First trace double event slide delta incoming)
open Mill.Socket (bare Quiet)
set_option Elab.async false

open Bell.Crest.Scan.Relay (field)

def board (k : Nat) (v : Bool) : Row := fun i => if i=point k then v else bare i

theorem level (k : Nat) : bare (point k)=false := by
  rw [Mill.Socket.bare,same (j:=59) (by unfold point base;omega)]
  decide

theorem clear (k : Nat) : board k false=bare := by
  funext i
  by_cases h : i=point k
  · rw [h,board,if_pos rfl,level]
  exact if_neg h

theorem changed (k : Nat) (i : Int) : board k false i≠board k true i ↔ i=point k := by
  by_cases h : i=point k <;> simp [board,h]

theorem armed (k : Nat) : Station (board k true) k := by
  intro a _
  unfold board Mill.Socket.bare
  rw [field]
  by_cases b : a=point k
  · rw [if_pos b,if_pos (by unfold point at b;omega)]
  rw [if_neg b,if_neg (by unfold point at b;omega)]
  split
  · rw [same (j:=60) (by unfold base at *;omega)]
    decide
  exact same (by unfold base;omega)

theorem west (k : Nat) : Arrival (board k true) k := by
  refine ⟨?_,if_pos rfl⟩
  intro i l
  rw [board,if_neg (by omega),Mill.Socket.bare]
  exact same (by unfold point base;omega)

theorem first (k : Nat) : First (double (trace (board k true) 2)) (event k) :=
  (armed k).pair

theorem silent (k t : Nat) : ¬double (trace (board k false) 2) t := by
  rw [clear]
  exact Mill.Socket.Quiet.absent Mill.Socket.neutral t

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Intercept
