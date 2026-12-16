import Rule30.DrumPitchLive
import Rule30.PulseCycle

/-! Absolute spacetime coordinates and common periodic western tails. -/
namespace Rule30.DrumPitch
open DrumMirror.Rail (shift shifted)
open Recurrent (frame translate toggle)
open Rotor.Front.Pulse (eventuallyRepeats half_period)
set_option Elab.async false
set_option maxHeartbeats 3000000

def stage (x : Row) (k : Nat) : Row := fun j => run x (39*k) (j-4-18*(k:Int))
def site (k : Nat) := -1-18*(k:Int)
def issue (n r k : Nat) := period n*r+issueAt k
def due (n r : Nat) := period n*r

theorem location (n : Nat) (v b : Bool) (tail : Row) (k : Nat) :
    stage (row n v b tail) k=advance (base n v b tail) k := by
  funext i
  rw [stage,row,shifted,clock,frame]
  congr 1 <;> omega

theorem rowStep (x : Row) (k : Nat) : stage x (k+1)=jump (stage x k) := by
  funext i
  unfold stage jump frame
  rw [show (fun j : Int => run x (39*k) (j-4-18*(k:Int)))=
      shift (run x (39*k)) (4+18*(k:Int)) by funext j;rw [shift];congr 1;omega,
    shifted,← run_add]
  congr 1 <;> omega

theorem lightAt (x : Row) (k : Nat) : light (stage x k)=run x (39*k+8) (site k) := by
  have j : stage x k=shift (run x (39*k)) (4+18*(k:Int)) := by
    funext i;rw [shift,stage];congr 1;omega
  rw [light,j,shifted,← run_add,site]
  congr 1
  omega

theorem tapAt (x : Row) (k : Nat) : tap (stage x k)=run x (39*k) (site k) := by
  rw [tap,stage,site]
  congr 1

theorem periodic (n : Nat) (v b : Bool) (tail : Row) : eventuallyRepeats (row n v b tail) := by
  apply half_period (39*period n) 0 (57*period n) (-4-57*(period n:Int))
    (by unfold period;omega)
  intro i l
  have e := (live n v b tail).next.left (i+4+57*(period n:Int)) (by omega)
  rw [← location,stage] at e
  rw [Ruler.frame,Ruler.frame,run,
    show i+↑(39*period n:Nat)=i+4+57*(period n:Int)-4-18*(period n:Int) by omega,e]
  rw [row,shift,base,if_pos (by omega)]
  exact congrArg (west n v) (by omega)

def veto (x : Row) (k : Nat) := toggle (run x (39*k+8)) (site k)

theorem switched (x : Row) (k : Nat) :
    changed (stage x k)=shift (veto x k) (4+18*(k:Int)) := by
  have j : stage x k=shift (run x (39*k)) (4+18*(k:Int)) := by
    funext i;rw [shift,stage];congr 1;omega
  funext i
  rw [changed,toggle,j,shifted,← run_add,shift,veto,toggle,site]
  split <;> split <;> first | rfl | omega

theorem afterVeto (x : Row) (k d : Nat) :
    tap (advance (reverse (stage x k)) d)=
      run (veto x k) (31+39*d) (site (k+1+d)) := by
  rw [tap,clock,frame]
  unfold reverse
  rw [translate,switched,← run_add,shifted,site]
  congr 1 <;> omega

end Rule30.DrumPitch
