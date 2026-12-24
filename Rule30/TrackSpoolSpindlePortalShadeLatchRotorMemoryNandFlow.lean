import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMemoryNandCycle
import Rule30.TrackSpoolSpindlePortalShadeLatchRotorDrive

/-!
Every command takes its input from the previous physical count.
After the last test, one fixed western word supplies the live
speed marker indefinitely. The affirmative speed gains one pulse
per record. The other speed keeps the count at zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 13000
set_option maxHeartbeats 26000000

namespace Shade.Latch.Rotor.Memory.Nand
open Grid.Revisit.ClockRail.Machine

namespace Count.Flow

def code : List Choice → Tape → Tape
  | [],s => s
  | q::v,s => q.load (code v s)
def ticks : List Choice → Nat
  | [] => 0
  | q::v => q.ticks+ticks v
def width : List Choice → Nat
  | [] => 0
  | q::v => q.width+width v
def result : List Choice → Bool → Bool
  | [],a => a
  | q::v,a => result v (q.result a)

variable {x s : Tape} {n : Nat}

theorem execute (v : List Choice) (l : 2≤n) (d : drop x (n+1)=code v s) :
    steps x (ticks v) (n+width v)=result v (x n) ∧
      drop (steps x (ticks v)) (n+width v+1)=s := by
  induction v generalizing x n with
  | nil => exact ⟨rfl,d⟩
  | cons q v ih =>
    rw [code] at d
    obtain ⟨h,t⟩ := step l d
    have u := ih (by omega) t
    rw [h,←steps_add,Nat.add_assoc n] at u
    exact u

theorem split (v w : List Choice) (s : Tape) : code (v++w) s=code v (code w s) := by
  induction v with
  | nil => rfl
  | cons q v ih => rw [List.cons_append,code,ih,code]

theorem stage (v w : List Choice) (q : Choice)
    (l : 2≤n) (d : drop x (n+1)=code (v++q::w) s) :
    Restart.At (steps x (ticks v+q.ticks)) (n+width v+q.width+1)
      (q.amount (result v (x n)),q.select (result v (x n))) (code w s) := by
  rw [split] at d
  obtain ⟨h,t⟩ := execute v l d
  rw [code] at t
  have u := writeCount (by omega) t
  rwa [h,←steps_add] at u

def time (v : List Choice) := ticks v+4
def ray (v : List Choice) := 2+width v+20
def buffer (v : List Choice) := (time v+119)/120
def wall (v : List Choice) := ray v+713*buffer v
def tape (v : List Choice) (a : Bool) :=
  Loop.start a (code v (Renew.adapter .keep Race.tail))

theorem phase (v : List Choice) : time v%15=4 := by
  induction v with
  | nil => rfl
  | cons q v ih =>
    rw [time,ticks,Choice.ticks]
    unfold time at ih
    omega

theorem sends (v : List Choice) (l : 2≤n)
    (d : drop x (n+1)=code v (Renew.adapter .keep Race.tail)) :
    Restart.At (steps x (time v)) (n+width v+20) (0,result v (x n)) Race.tail := by
  obtain ⟨h,t⟩ := execute v l d
  obtain ⟨u,r⟩ := Renew.release (by omega) t
  rw [h] at u
  rw [time,steps_add]
  exact ⟨by omega,u,r⟩

theorem release (v : List Choice) (a : Bool) :
    Restart.At (steps (tape v a) (time v)) (ray v) (0,result v a) Race.tail :=
  sends (x:=tape v a) (n:=2) v (by decide) (Rec.tail _ _ _)

theorem exterior (v : List Choice) (a : Bool) :
    drop (tape v a) (wall v)=Race.Lock.phase 4 := by
  have e := Restart.Sync.recover (release v a).2.2
  rw [Race.Lock.phase,Race.Lock.bits,phase] at e
  exact e

theorem running (v : List Choice) (a : Bool) (k : Nat) :
    Restart.At (steps (tape v a) (time v+495*k)) (ray v+713*k)
      ((result v a).toNat*k,result v a) Race.tail := by
  have h := Decision.Drive.endless (release v a) k
  rw [←steps_add,Nat.zero_add] at h
  exact h

theorem sample (v : List Choice) (a : Bool) (k r : Nat) (l : r≤(result v a).toNat*k) :
    let t := time v+495*k+15*r
    let d := ray v+713*k-1
    Rule30.run (RingScan.row (tape v a)) t (↑t-↑d)=(r != (result v a).toNat*k) := by
  have h := running v a k
  rw [show ray v+713*k=ray v+713*k-1+1 by unfold ray;omega] at h
  have u := digit h l
  rw [←steps_add,←run_eq,atTime,Cascade.frame,Int.zero_add] at u
  exact u

end Count.Flow

end Shade.Latch.Rotor.Memory.Nand
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
