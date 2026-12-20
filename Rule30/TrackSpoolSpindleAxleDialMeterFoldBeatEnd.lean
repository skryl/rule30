import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatCause

/-!
One moving pulse per visit. The marker is high at all earlier visits.
It drops on the release visit exactly for the zero payload. At that
visit the actual low pair is negated instead of decremented.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
open Ruler (frame)
open Packet (Has trit)
open Parity (endMark hit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 2600

def mark (x : Row) (j : Int) (k : Nat) := frame x (readAt k+35) (j-180)
def last (x : Row) (j : Int) (n : Nat) :=
  output (frame x (readAt n)) j

theorem residue (s : Pair) (k : Nat) : val (runFrom s k)=(val s+3*k)%4 := by
  induction k with
  | zero =>
    rw [runFrom,show 3*0=0 by rfl,Nat.add_zero]
    rcases s with ⟨a,b⟩
    cases a <;> cases b <;> decide
  | succ k ih =>
    rw [runFrom,(arithmetic _).1,ih]
    omega

variable {x : Row} {j : Int} {n k : Nat} {v : Bool} {s : Pair}

theorem Live.marker (h : Live x j n v s) (a : k≤n) : mark x j k=(!hit k n v) := by
  have q := (h.access a).2.1
  have t : ∀p b : Bool,(pulse p b).testBit 15=(!b) := by decide +kernel
  have g := t (runFrom s k).2 (hit k n v)
  rw [q 15 (by decide),show j-195+↑(15:Nat)=j-180 by omega,←Ruler.add] at g
  exact g

theorem Live.finish (h : Live x j n v s) :
    (∀k,k<n → mark x j k=true) ∧ mark x j n=v ∧
    last x j n=(if v then dec (runFrom s n) else neg (runFrom s n)) ∧
    val (last x j n)=(if v then (val s+3*(n+1))%4 else (4-((val s+3*n)%4))%4) := by
  have q := h.marker (Nat.le_refl _)
  have t := (h.access (Nat.le_refl n)).2.2.2.2
  have l : hit n n v=(!v) := by simp [hit,endMark,Parity.live]
  refine ⟨?_,by rw [l,Bool.not_not] at q;exact q,?_,?_⟩
  · intro k a
    rw [h.marker (Nat.le_of_lt a)]
    simp [hit,endMark,Parity.live,Nat.ne_of_lt a]
  · rw [last,t,l]
    cases v <;> rfl
  rw [last,t,l,apply]
  cases v
  · simp only [Bool.not_false,if_true,Bool.false_eq_true,if_false,(arithmetic _).2,residue]
  · simp only [Bool.not_true,if_true,Bool.false_eq_true,if_false,(arithmetic _).1,residue]
    omega

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat
