import Rule30.CopperPrismClock

/-! Each larger installation retains the entire earlier eastern space-time region at once, after a single translation. This includes every earlier low and high contact, even on negative examples. -/
namespace Rule30.Copper.Prism
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
theorem nested (c : Clock) (j k : Nat) (l : j≤k) (t : Nat) (i : Int) (h : c.tap j≤i) :
    c.row (GuardBank.adjust c k+t) i=c.row (GuardBank.adjust c j+t) i := by
  induction l with
  | refl => rfl
  | @step k e ih =>
    rw [GuardBank.adjust]
    split
    · exact ih
    rw [Nat.add_right_comm,(c.front _ _).2 _ (Int.lt_of_lt_of_le
      (c.decreasing (Nat.lt_succ_of_le e)) h),ih]

variable {j k : Nat}
theorem inner (l : j≤k) : (socket p w k).ray≤(socket p w j).ray := by
  rcases Nat.eq_or_lt_of_le l with rfl|e
  · exact Int.le_refl _
  apply Int.le_of_lt
  exact (socket p w k).clock.decreasing (show command j+1<command k+1 by unfold command;omega)

theorem overlap (l : j≤k) (i : Int) (h : (socket p w j).ray≤i) :
    (socket p w k).seed (input w) i=(socket p w j).seed (input w) i := by
  rw [(socket p w k).above _ _ (Int.le_trans (inner p w l) h),
    (socket p w j).above _ _ h]
  exact nested (socket p w j).clock (command j+1) (command k+1)
    (by unfold command;omega) (age 0 (input w)) i h

theorem movie (l : j≤k) (t : Nat) (i : Int) (h : (socket p w j).ray≤i) :
    frame (x p w k) t (i-(socket p w k).station)=
      frame (x p w j) t (i-(socket p w j).station) := by
  rw [board,board,Socket.physical,Socket.physical]
  exact Ruler.same (overlap p w l) _ _ h

def site (j k : Nat) : Int :=
  (socket p w j).ray-(socket p w k).station+↑(socket p w j).tick

theorem preserved (l : j≤k) :
    run (x p w k) (socket p w j).tick (site p w j k)=head p w j := by
  unfold site
  change frame _ _ _=_
  rw [movie p w l _ _ (Int.le_refl _),Ruler.frame]
  have g := (socket p w j).position
  have h := (socket p w j).place
  rw [show (socket p w j).ray-(socket p w j).station+↑(socket p w j).tick=
    (socket p w j).origin by omega]
  exact pin p w j

end Rule30.Copper.Prism
