import Rule30.CompassQueueEncoding
import Rule30.WatchRayBit
import Rule30.Plan.Packed

/-!
A stationary output on the left of a Queue board. Keep the entire
right half starting exactly at a chosen ray. The moving reader meets
that ray after the prescribed number of ordinary Rule 30 ticks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Station
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (Code)
open Watched.Control.Motion.Vault

def suffix (p : Program) (w : Word) (r : Int) : Nat :=
  Plan.Packed.pack (fun i => (Queue.code p).row w (r+↑i)) (stop p+1-r).toNat

theorem unpack (p : Program) (w : Word) (r : Int) (i : Nat) :
    (suffix p w r).testBit i=(Queue.code p).row w (r+↑i) := by
  rw [suffix,Plan.Packed.pack_bit]
  by_cases a : i<(stop p+1-r).toNat
  · rw [decide_eq_true a,Bool.true_and]
  rw [decide_eq_false a,Bool.false_and,Queue.encoded,outside p w _ (.inr (by omega))]

theorem appears (p : Program) (w : Word) (r : Int) (t i : Nat) :
    (Ray.walk (suffix p w r) t).testBit i=frame ((Queue.code p).row w) t (r+↑i) := by
  induction t generalizing i with
  | zero => rw [Ray.walk,unpack,Ruler.origin]
  | succ t ih =>
    rw [Ray.walk,Ray.hop_bit,ih,ih,ih,Ruler.frame,Ruler.frame,Ruler.frame,Ruler.frame,run,Rule30.step]
    congr 2 <;> omega

def probe (n : Nat) := Ray.reader n false 0
def start (n : Nat) : Int := ↑(probe n).startAt+1
def due (n : Nat) := (probe n).ready []+1
def armed (n x : Nat) := (probe n).initialAt x

theorem guarded (n x : Nat) :
    Ray.Report (armed n x) (due n) (Ray.reply n false x) := by
  have z := Ray.alarm_time (x:=x) (a:=[]) (k:=0) rfl (Nat.le_refl _) n false
  change Ray.Report (Watched.Control.FeedRail.shift (0+(probe n).startAt)
    (Watched.Control.build ((probe n).patch x) x)) (due n) (Ray.reply n false x) at z
  rw [Nat.zero_add] at z
  exact z

theorem phase (x n : Nat) (a : n%2=0) :
    Ray.reply n false x=(Ray.walk x n).testBit 0 := by
  simp [Ray.reply,Ray.extra,Ray.readout,Ray.extract,Ray.letter,a]

theorem cut (n x t i : Nat) :
    run (armed n x) t (start n+↑i+↑t)=(Ray.walk x t).testBit i := by
  rw [armed,Ray.Probe.initialAt,Watched.Control.FeedRail.moved,Watched.Control.FeedRail.shift,start,
    show (↑(probe n).startAt:Int)+1+↑i+↑t-↑(probe n).startAt=1+↑i+↑t by omega]
  exact Ray.above _ _ _ _

def splice (p : Program) (w : Word) (r : Int) (n : Nat) := armed n (suffix p w r)

theorem retained (p : Program) (w : Word) (r : Int) (n t : Nat) (i : Int) (a : r≤i) :
    frame (splice p w r n) t (start n-r+i)=frame ((Queue.code p).row w) t i := by
  obtain ⟨j,h⟩ : ∃ j : Nat, i=r+↑j := ⟨(i-r).toNat,by omega⟩
  rw [h,show start n-r+(r+↑j)=start n+↑j by omega,splice,←appears]
  exact cut _ _ _ _

theorem signal (p : Program) (w : Word) (r : Int) (n : Nat) (a : n%2=0) :
    Ray.Report (splice p w r n) (due n) (frame ((Queue.code p).row w) n r) := by
  have z := guarded n (suffix p w r)
  rw [phase _ _ a,appears,Int.natCast_zero,Int.add_zero] at z
  exact z

theorem observed (p : Program) (w : Word) (r : Int) (n : Nat) (a : n%2=0) :
    Watched.alarm.eventually (splice p w r n) ↔
      run (splice p w r n) n (start n+↑n)=true := by
  change _ ↔ frame (splice p w r n) n (start n)=true
  rw [show start n=start n-r+r by omega,retained _ _ _ _ _ _ (Int.le_refl _)]
  have b := signal p w r n a
  cases h : frame ((Queue.code p).row w) n r <;> rw [h] at b
  · exact ⟨fun v => False.elim (b v),fun v => False.elim (Bool.false_ne_true v)⟩
  exact ⟨fun _ => rfl,fun _ => ⟨_,b.1⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Station
