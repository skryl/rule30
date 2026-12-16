import Rule30.TrackChimeConeWalk

/-! Even with arbitrary finite omissions, the first loss is known
before the second probe starts. The verdict precedes the next command. -/
namespace Rule30.TrackChime.Cone
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open ForwardLoom.Spur
open Short (Choices)
set_option Elab.async false
set_option maxHeartbeats 1400000

variable (p : CTS.Program) (w : Word) (x : Row) (c : Choices)

def report (i : Nat) := right p w x c i+10*half p w i
def here (i : Nat) := wait x (left p w x c i) (half p w i)
def there (i : Nat) := wait x (right p w x c i) (half p w i)

theorem stored (i : Nat) :
    read p w x c i=classify (here p w x c i) (there p w x c i) := rfl

theorem travel (i : Nat) :
    left p w x c i+18*half p w i≤right p w x c i := by
  unfold left right partner epoch
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (c.inside i))) _) _

theorem windows (i : Nat) :
    left p w x c i+9*half p w i+5<right p w x c i ∧
    right p w x c i+9*half p w i+5<report p w x c i := by
  have := travel p w x c i
  have := large p w i
  unfold report
  omega

theorem progress (i : Nat) :
    (walk p w x c i).elapsed≤(walk p w x c (i+1)).elapsed := by
  rw [walk,Penta.Observer.advance]
  split
  · exact Nat.le_add_right _ _
  rw [Walker.advance]
  exact Nat.le_add_right _ _

theorem elapsed (i j : Nat) (e : i≤j) :
    (walk p w x c i).elapsed≤(walk p w x c j).elapsed := by
  induction j with
  | zero => rw [show i=0 by omega];omega
  | succ j ih =>
    by_cases l : i=j+1
    · rw [l];omega
    exact Nat.le_trans (ih (by omega)) (progress p w x c j)

theorem before (i j : Nat) (l : i<j) : report p w x c i<left p w x c j := by
  have b : 8*half p w i≤half p w j := by
    rw [half,half,Nat.mul_left_comm 8]
    apply Nat.mul_le_mul_left
    rw [show 8=2^3 from rfl,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold rank;omega)
  have f : skip (3*i) false≤skip (3*j) false := by
    rw [TrackClock.headSkip,TrackClock.headSkip]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have a := Nat.mul_le_mul_left (period p w)
    (Nat.mul_le_mul_right 4096 (Nat.add_le_add (elapsed p w x c i j (by omega)) f))
  have k := Nat.mul_le_mul (Nat.mul_le_mul_left 80 (c.ahead i j l))
    (show half p w i≤half p w j by omega)
  have z := large p w i
  unfold report left right partner epoch start due
  omega

theorem events (i : Nat) :
    LossTime (row p w) (left p w (row p w) c i) (half p w i)
      (lag p w i (lead (line p w i).head?)) ∧
    LossTime (row p w) (right p w (row p w) c i) (half p w i)
      (lag p w i (trail (line p w i).head?)) := by
  rw [left,right,start,stamp p w (ready p w c i)]
  exact truth p w i _ _ _

end Rule30.TrackChime.Cone
