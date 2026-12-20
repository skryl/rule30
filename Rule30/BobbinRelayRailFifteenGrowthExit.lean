import Rule30.BobbinRelayRailFifteenGrowthPeriod
import Rule30.BobbinRelayRailFifteenBranchPickFlipRun
import Rule30.BobbinRelayRailFifteenBranchPickFlipLogic

/-!
At a chosen exit, use the current marker as the low bit of a count.
Three returns already pay for all 77 inverse scans of the receiver.
The resulting **profile** exists at an ordinary forward date. Reading
its last pulse is a separate scheduled observation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Repeat
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def exitTape (k : Nat) (s : Tape) := plan k (Flip.feed s)
def result (i : Nat) (b : Bool) (k : Nat) := i+2*k+(toggle b k).toNat
def width (k : Nat) := 42*k+594
def time (k : Nat) := 28*k-77

variable {x s : Tape} {n i k : Nat} {b : Bool}

theorem cancelSoon (x : Tape) {j k : Nat} (l : j≤k) :
    passes (steps x k) j=steps x (k-j) := by
  rw [show k=k-j+j by omega,steps_add,reverse_cancel,Nat.add_sub_cancel]

theorem cancelLate (x : Tape) {j k : Nat} (l : j≤k) :
    steps (passes x j) k=steps x (k-j) := by
  rw [show k=j+(k-j) by omega,steps_add,cancel,Nat.add_sub_cancel_left]

theorem exit (l : 2≤n) (t : 3≤k) (h : At x n (Flip.incoming b i))
    (v : drop x n=exitTape k s) :
    Loaded (steps x (time k)) (n+width k) (result i b k) s := by
  obtain ⟨a,c⟩ := tick (s:=Flip.feed s) k l h v
  have e := Flip.loaded a c
  rw [cancelSoon x (by omega),Nat.add_assoc] at e
  exact e

theorem launchExit (b : Bool) (s : Tape) (t : 3≤k) :
    Loaded (atTime (Flip.init b (exitTape k s)) (time k)) (44+width k)
      (result 0 b k) s := by
  rw [run_eq]
  exact exit (by decide) t (Flip.boot _ _) (Flip.tail _ _)

theorem computed (t : 3≤k) (h : Loaded x n i (Flip.lookup (exitTape k s))) :
    Loaded (atTime x (28*k-80)) (n+98+width k) (result 0 (i == 0) k) s := by
  obtain ⟨a,v⟩ := Flip.zero h
  have e := exit (by omega) t a v
  rw [time,cancelLate _ (by omega),show 28*k-77-3=28*k-80 by omega] at e
  rw [run_eq];exact e

theorem intervention (t : 3≤k) (h : Loaded x n i (Flip.lookup (exitTape k s)))
    (v : Bool) :
    Loaded (atTime (replace (passes x 3) (n+13) v) (time k)) (n+98+width k)
      (result 0 v k) s := by
  obtain ⟨a,c⟩ := Flip.forced h v
  rw [run_eq];exact exit (by omega) t a c

theorem programmed {w : Rail.Word} (t : Flip.depth w+77≤28*k)
    (h : Loaded x n i (Flip.table w (exitTape k s))) :
    Loaded (atTime x (28*k-(Flip.depth w+77))) (n+Flip.distance w+width k)
      (result 0 (Dispatch.result w (i == 0)) k) s := by
  obtain ⟨a,v⟩ := Flip.program h
  have e := exit (k:=k) (by unfold Flip.distance;omega) (by omega) a v
  rw [time,cancelLate _ (by omega),show 28*k-77-Flip.depth w=28*k-(Flip.depth w+77) by omega] at e
  rw [run_eq];exact e

theorem separate (i k : Nat) (b : Bool) :
    result i (!b) k ≠ result i b k := by
  have z : toggle (!b) k=(!toggle b k) := by
    induction k with
    | zero => rfl
    | succ j ih => rw [toggle,ih];rfl
  unfold result
  rw [z]
  cases toggle b k <;> simp

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Repeat
