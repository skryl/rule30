import Rule30.TrackSpoolSpindlePassStock

/-!
A lane starts with a literal X byte. Its command schedule depends
only on its ordinal and the requested number of phase-zero turns.
At pass k it physically emits its Y record if its ordinal is a
multiple of 2^k. The next live byte is determined by the current
record and the next prescheduled keep or drop operation.
-/
namespace Rule30.TrackSpool.Spindle.Pass
open Ruler (frame)
set_option maxHeartbeats 3500000

def mode (i k : Nat) :=
  if 2^k∣i then if 2^(k+1)∣i then Mode.keep else .drop else .vacant
def select (i k : Nat) (a : Bool) := if 2^k∣i then some a else none
def schedule (i k : Nat) : Nat → List Mode
  | 0 => []
  | n+1 => mode i k::schedule i (k+1) n

def Lane (x : Row) (j : Int) (i k n : Nat) (a : Bool) :=
  Letter x j (select i k a) ∧ Stock x j (schedule i k n)

theorem size (i k n : Nat) : (schedule i k n).length=n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [schedule,List.length_cons,ih]

theorem initial (i : Nat) (a : Bool) : select i 0 a=some a := by simp [select]

theorem beforeSlot (i k : Nat) (a : Bool) : now (mode i k) a=select i k a := by
  unfold mode select
  split <;> first | rfl | split <;> rfl

theorem afterSlot (i k : Nat) (a : Bool) : after (mode i k) a=select i (k+1) a := by
  by_cases h : 2^(k+1)∣i
  · have k0 : 2^k∣i := Nat.dvd_trans (by rw [Nat.pow_succ];exact Nat.dvd_mul_right ..) h
    rw [mode,if_pos k0,if_pos h,select,if_pos h]
    rfl
  rw [mode,if_neg h,select,if_neg h]
  split <;> rfl

variable {x : Row} {j : Int} {i k n : Nat} {a : Bool}

theorem Lane.step (h : Lane x j i k (n+1) a) :
    Record (frame x 7) (j-14) (select i k a) ∧ Lane (frame x 14) (j-24) i (k+1) n a := by
  obtain ⟨g,s⟩ := h
  rw [←beforeSlot] at g
  rw [schedule] at s
  have p := s.send g
  rw [beforeSlot,afterSlot] at p
  exact p

theorem Lane.run (h : Lane x j i 0 n a) (l : k≤n) :
    Lane (frame x (14*k)) (axis j k) i k (n-k) a := by
  induction k with
  | zero => simpa [axis,Ruler.origin] using h
  | succ k ih =>
    have s := ih (by omega)
    rw [show n-k=n-(k+1)+1 by omega] at s
    rw [Nat.mul_succ,Ruler.add,show axis j (k+1)=axis j k-24 by unfold axis;omega]
    exact s.step.2

theorem Lane.literal (h : Lane x j i 0 n a) (l : k<n) :
    Letter (frame x (14*k)) (axis j k) (select i k a) ∧
    Record (frame x (14*k+7)) (axis j k-14) (select i k a) ∧
    Letter (frame x (14*k+14)) (axis j k-24) (select i (k+1) a) := by
  have s := h.run (Nat.le_of_lt l)
  rw [show n-k=n-(k+1)+1 by omega] at s
  rw [Ruler.add _ _ 7,Ruler.add _ _ 14]
  exact ⟨s.1,s.step.1,s.step.2.1⟩

end Rule30.TrackSpool.Spindle.Pass
