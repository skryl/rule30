import Rule30.CouplerCompactResult

/-! A packed ordinary-tick check for constructing finite charts. -/
namespace Rule30.Coupler.Wicket.Compact
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)


variable {a : Int} {k m n : Nat} {x y z : Row}
variable {w : Nat → Nat}

theorem base (a : Int) (w : Nat → Nat) (t : Nat) :
    Base (read a w t) a (2+39*↑t) := by
  intro i l
  rw [read,if_pos l];congr 1;omega

theorem packed (a : Int) (w : Nat → Nat) (t n : Nat) :
    word (read a w t) a n=w t%2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases g : i<n
  · rw [word_bit _ _ g,read,if_neg (by omega),decide_eq_true g,Bool.true_and,
      show (a+↑i-a).toNat=i by omega]
  rw [decide_eq_false g,Bool.false_and,Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (short ..) (Nat.pow_le_pow_right (by decide) (by omega)))]

def Check (w : Nat → Nat) (n t : Nat) :=
  (bit (1+39*↑t)=true ∨ (w t).testBit 0=bit (2+39*↑t)) ∧
  Center.driven (w t%2^(n+1)) (bit (1+39*↑t))%2^n=w (t+1)%2^n

instance (w : Nat → Nat) (n t : Nat) : Decidable (Check w n t) := by
  unfold Check;infer_instance

theorem edge {t : Nat} (g : Check w n t) (a : Int) (j : Nat) (l : j≤n) :
    step (read a w t) (a-1+↑j)=read a w (t+1) (a-1+↑j) := by
  have f := base a w t
  cases j with
  | zero =>
    have b : Base (step (read a w t)) a (2+39*↑t+39) := by
      have p := f.next (d:=false) (.inr (by
        rw [show (2:Int)+39*↑t-1=1+39*↑t by omega,read,if_neg (by omega),Int.sub_self]
        exact g.1))
      simpa [back] using p
    rw [b _ (by omega),base a w (t+1) _ (by omega)];congr 1
  | succ j =>
    have d := Center.Masks.word_next (read a w t) (a-1) n
    rw [Int.sub_add_cancel,f _ (by omega),show 2+39*↑t+(a-1-a)=1+39*↑t by omega,
      packed,g.2,←packed a w (t+1)] at d
    rw [show a-1+↑(j+1:Nat)=a+↑j by omega,←word_bit (step (read a w t)) a (show j<n by omega),d,
      word_bit _ _ (show j<n by omega)]

end Rule30.Coupler.Wicket.Compact
