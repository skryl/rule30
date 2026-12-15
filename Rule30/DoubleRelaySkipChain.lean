import Rule30.DoubleRelaySkipWrite

/-!
For Y = 2^(k+1)-1, the same unedited orbit contains k ordered
control writes. A single reversal at any one of these points
selects complementary strips for the rest of the run and changes
the stationary detector with its earlier samples preserved.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Skip
open Wire (At site flow)
open Fixed (Bits)

def ones (k : Nat) : Bits := List.replicate (k+1) true

theorem nextOnes (k : Nat) : ones (k+1)=true::ones k := List.replicate_succ

theorem peak (k : Nat) : Frame.Peak (ones k) := by
  induction k with
  | zero => exact .one
  | succ k ih => rw [nextOnes];exact .more _ ih

theorem large (k : Nat) : value (ones k)+1=2^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nextOnes,value,Nat.pow_succ,←ih,show true.toNat=1 by rfl]
    omega

theorem trim (k : Nat) : Frame.trim (ones k)=ones k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nextOnes,Frame.trim,if_neg (by simp),ih]

theorem invert (k : Nat) (q : Bool) : outcome (ones k) (!q)=(!outcome (ones k) q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => rw [nextOnes,outcome,outcome];exact ih (!q)

def visit : Nat → Nat → Nat
  | _,0 => 0
  | 0,_+1 => 0
  | k+1,i+1 => duration (ones k).tail+visit k i

def epoch (xs : Bits) (k i : Nat) := wait (bank .turn xs 1) (ones k)+visit k i

variable {k i m : Nat} {q : Bool} {x y : Row}

theorem visitNext (h : i<k) :
    visit k (i+1)=visit k i+duration (ones (k-i-1)).tail := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rw [visit,visit,visit,Nat.sub_zero,Nat.add_zero,Nat.zero_add,Nat.add_sub_cancel]
    | succ i =>
      rw [visit,visit,ih (i:=i) (by omega),Nat.succ_sub_succ_eq_sub,Nat.add_assoc]

theorem strict (xs : Bits) (h : i<k) : epoch xs k i<epoch xs k (i+1) := by
  rw [epoch,epoch,visitNext h]
  have a := Nat.two_pow_pos (ones (k-i-1)).tail.length
  unfold duration
  omega

theorem progress (h : At m x (tape (route (ones (k+1)))) q) :
    At m (run x (duration (ones k).tail)) (tape (route (ones k))) (!q) := by
  have e := peak k
  rw [nextOnes] at h
  cases a : ones k with
  | nil => exact False.elim (e.nonempty a)
  | cons c bs =>
    rw [a] at e h
    exact travel e h

theorem atLevel (h : At m x (tape (route (ones k))) q) (i : Nat) (e : i≤k) :
    At m (run x (visit k i)) (tape (route (ones (k-i)))) (Layout.flip q i) := by
  induction k generalizing i x q with
  | zero =>
    have a : i=0 := by omega
    subst i;exact h
  | succ k ih =>
    cases i with
    | zero => exact h
    | succ i =>
      rw [visit,run_add,Nat.succ_sub_succ_eq_sub,Clock.alternate]
      exact ih (progress h) i (by omega)

theorem Fork.chain (h : Fork m (ones k) x y q) (i : Nat) (e : i≤k) :
    Fork m (ones (k-i)) (run x (visit k i)) (run y (visit k i)) (Layout.flip q i) := by
  have a := atLevel h.altered.ready i e
  rw [Wire.flipNot] at a
  exact fork (Skip.peak _) (atLevel h.ordinary.ready i e) a

theorem openAt (xs : Bits) (k i : Nat) (e : i≤k) :
    At (digits xs (ones k)) (run (data xs (ones k)) (epoch xs k i))
      (tape (route (ones (k-i)))) (Layout.flip (Pair.low (value xs)) i) := by
  have h := ready xs (ones k)
  rw [payload,setup,trim] at h
  have g := atLevel (launch (peak _) (strip .turn xs) h) i e
  rw [←run_add] at g
  exact g

end Rule30.Two.Feedback.Five.Watch.Fold.Skip
