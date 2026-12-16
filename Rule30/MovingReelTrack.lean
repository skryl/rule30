import Rule30.MovingReelSparkCausal
import Rule30.DoubleRelayBobbinTrack

/-!
One incoming pulse selects between two recurrent Track executions.
After the launch there are no prepared commands. The same sites
give the strobe, phase, length and literal tape in both executions.
-/
namespace Rule30.MovingReel.Track
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race hiding State
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Cancel.Feedback (wall target)
open DoubleRelay.Bobbin.Track (machine)
open DoubleRelay.Bobbin.Weave (State)

def program : Word := [false,true,true,false,true]
def initial (b : Bool) : State := (b,program)
def device := machine program
def pulse (n : Nat) (b : Bool) := List.replicate n false++[b]
def seed (n : Nat) (b : Bool) := Spark.seed (pulse n b)
def entry (n : Nat) := Spark.done n+2
def reference (b : Bool) := if b then target true else wall
def start (b : Bool) := run (reference b) 2

def strobe (z : Row) := z 6 && !z 8 && !z (-12)
def length (z : Row) :=
  if z (-10) then (if z 7 then 2 else 3) else (if z 7 then 6 else 5)
def read (z : Row) : State :=
  (z 9,[z (-5),z (-11),z 5,z 10,z 0,z 4].take (length z))
def view (z : Row) := (strobe z,read z)

theorem nearby {x y : Row} (h : ∀j,-12≤j → j≤10 → x j=y j) : view x=view y := by
  simp only [view,strobe,read,length,
    h 6 (by decide) (by decide),h 8 (by decide) (by decide),h (-12) (by decide) (by decide),
    h 9 (by decide) (by decide),h (-5) (by decide) (by decide),h (-11) (by decide) (by decide),
    h 5 (by decide) (by decide),h 10 (by decide) (by decide),h 0 (by decide) (by decide),
    h 4 (by decide) (by decide),h (-10) (by decide) (by decide),h 7 (by decide) (by decide)]

theorem zeroes (i n : Nat) (b : Bool) : Spark.slots i (pulse n b)=Spark.slots (i+n) [b] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [pulse,List.replicate_succ,List.cons_append,Spark.slots,
      show i+(n+1)=i+1+n by omega]
    exact ih _

theorem wallAt (n : Nat) : run ether (Spark.done n)=wall := by
  funext j
  rw [periodic,wall]
  apply Rotor.Front.Pair.Compass.Queue.Flare.same
  rw [(Spark.dates _).2,(Spark.dates _).1];omega

theorem installed (n : Nat) (b : Bool) : run (seed n b) (Spark.done n)=reference b := by
  rw [seed,Spark.seed,zeroes,Nat.zero_add]
  cases b
  · rw [Spark.slots,Spark.slots,Cancel.Feedback.Cascade.layout]
    exact wallAt n
  let z := Cancel.Feedback.Cascade.layout 0 0 (Spark.slots n [true])
  have h : Spark.Port z 0 n [true] false :=
    ⟨by rw [(Spark.dates n).1];omega,fun _ l=>False.elim (by omega),rfl⟩
  funext j
  rw [show run z (Spark.done n)=_ from h.installed,Cancel.Feedback.Cascade.splice,
    Cancel.Feedback.Cascade.reference_end (by unfold Cancel.Feedback.visit Cancel.base;omega),
    Spark.armed]
  split
  · rw [Spark.slots,Cancel.Feedback.Cascade.layout,wallAt]
    exact (Cancel.Feedback.low _ (by omega)).symm
  rfl

theorem ready (n : Nat) (b : Bool) : run (seed n b) (entry n)=start b := by
  rw [entry,run_add,installed,start]

theorem external (n : Nat) (b : Bool) (j : Int)
    (h : j<6-32*↑(Spark.clock (n+1)) ∨ -40<j) : seed n b j=ether j := by
  apply Spark.exterior
  simpa [pulse] using h

end Rule30.MovingReel.Track
