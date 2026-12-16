import Rule30.PentaCordGate
import Rule30.PentaDriveLasting

/-! The two five-state packets 3 and 4 differ only at site 7. Their first generated comparison at (-1,8) can set either packet on the next visit by the same sequence of commands. -/
namespace Rule30.Penta.Delay
open Rule30.Two.Feedback
open Five (Live Held packet load act eval compose)
open Five.Dwell (profile)
open Print (stepBy pulse)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {x y : Row} {s : Digit} {b : Bool} {u v : Word}

def phase (b : Bool) : Digit := if b then 4 else 3
def entered (b : Bool) : Digit := if b then 2 else 1

theorem packetBit (h : Live x v y (phase b)) : x 7=b := by
  have e : (packet (phase b)).testBit 7=x 7 := h.data 7 (by decide)
  rw [←e]; cases b <;> rfl

theorem output (h : Live x (false::v) y (phase b)) : run x 8 (-1)=b := by
  rw [Print.flash h]
  cases b <;> rfl

theorem advances (h : Live x (false::v) y (phase b)) :
    Live (stepBy x 1) v y (entered b) := by
  have e : Five.act false (phase b)=entered b := by cases b <;> rfl
  rw [←e]
  exact h.next

def resume (x : Row) (c : Bool) : Row := fun i => run (Cord.set (run x 8) c) 31 (i-18)

theorem same (h : Live x (false::v) y (phase b)) :
    resume x b=stepBy x 1 := by
  have p : Cord.set (run x 8) b=run x 8 := by
    funext i
    rw [Cord.set]
    split
    · rename_i e;rw [e,output h]
    rfl
  unfold resume
  rw [p]
  funext i
  rw [←run_add];rfl

theorem link (h : Live x (false::v) y (phase b)) (c : Bool) :
    Live (resume x c) v y (entered c) := by
  by_cases e : c=b
  · rw [e,same h]
    exact advances h
  have a : Cord.set (run x 8) c=Drive.switch x := by
    funext i
    rw [Cord.set,Drive.switch,Recurrent.toggle]
    split
    · rename_i k;rw [k,output h];cases b <;> cases c <;> simp_all
    rfl
  have f : Drive.other false (phase b)=entered c := by
    cases b <;> cases c <;> first | rfl | contradiction
  unfold resume
  rw [a,Cord.modified,←f]
  exact Drive.feedback h

theorem placed (x : Row) (c : Bool) (n : Nat) :
    pulse (resume x c) n=run (Cord.set (run x 8) c) (39*(n+1)) (-1-18*↑(n+1:Nat)) := by
  unfold resume
  rw [Print.physical,Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem routed (x : Row) (n : Nat) (i : Int) :
    stepBy x n i=run x (39*n) (i-18*↑n) := by
  rw [Print.stepBy,Recurrent.frame]
  congr 1 <;> omega

end Rule30.Penta.Delay
