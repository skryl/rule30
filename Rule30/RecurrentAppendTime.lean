import Rule30.RecurrentAppend

/-!
A clock aligning old outputs with each newly produced pair. In the
finite program the output tick is 59. The recurring extension has
alternating output ticks 1,139 and 327. The hop aligns both clocks
while leaving whole earlier regions fixed in right-moving coordinates.
-/
namespace Rule30.Recurrent.Append
open Line

inductive Kind where
  | loaded
  | add (b : Bool)

def kind (m i : Nat) : Kind :=
  if i < m then .loaded else .add (decide ((i-m)%2=1))

def time : Kind → Nat
  | .loaded => 59
  | .add b => stop b

def slotAt : Kind → Bool → Int
  | .loaded, v => if v then -5 else -9
  | .add b, v => slot b v

def depth (k : Nat) := 3000+38*k
def period (k : Nat) := 2^(12*depth k)
def quotient (k : Nat) := (period k-1)/13

def mult (a b : Kind) := 1664 + time b-time a
def gap (a b : Kind) (k : Nat) := 128 + mult a b * quotient k

def epoch (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => epoch m i + gap (kind m i) (kind m (i+1)) (epoch m i)

def stamp (m i : Nat) := 13*epoch m i + time (kind m i)

def delays (m i : Nat) :=
  (gap (kind m i) (kind m (i+1)) (epoch m i)-96)/8

theorem slots (a : Kind) (v : Bool) : -1600 ≤ slotAt a v ∧ slotAt a v < 0 := by
  cases a with
  | loaded => cases v <;> decide
  | add b => cases b <;> cases v <;> decide

theorem ticks (a : Kind) : time a ≤ 1139 := by
  cases a with
  | loaded => decide
  | add b => cases b <;> decide

private theorem residue (n : Nat) : (2^(12*n))%13 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem split (k : Nat) : period k = 13*quotient k+1 := by
  have h : period k%13=1 := residue _
  unfold quotient
  omega

theorem unit (k : Nat) : quotient k % 8 = 3 := by
  have h : period k % 8 = 0 := by
    have l : 3 ≤ 12*depth k := by unfold depth;omega
    rw [period,show 12*depth k = (12*depth k-3)+3 by omega,Nat.pow_add]
    exact Nat.mul_mod_left _ _
  have a := split k
  omega

theorem sync (a b : Kind) (k : Nat) :
    13*gap a b k + time b = time a + mult a b * period k := by
  have t := ticks a
  rw [split,gap,Nat.mul_add (mult a b),Nat.mul_one,
    show mult a b*(13*quotient k) = 13*(mult a b*quotient k) by
      rw [← Nat.mul_assoc,Nat.mul_comm (mult a b),Nat.mul_assoc]]
  have e : mult a b + time a = 1664+time b := by unfold mult;omega
  omega

theorem skip_mark (m i : Nat) :
    stamp m (i+1) = stamp m i + mult (kind m i) (kind m (i+1)) * period (epoch m i) := by
  rw [stamp,epoch,Nat.mul_add,Nat.add_assoc,sync,← Nat.add_assoc,stamp]

theorem growth (m i : Nat) : epoch m i+128 ≤ epoch m (i+1) := by
  rw [epoch,gap]
  omega

theorem distance {i j : Nat} (m : Nat) (le : i ≤ j) : epoch m i ≤ epoch m j := by
  induction le with
  | refl => omega
  | @step j _ ih => change epoch m i ≤ epoch m (j+1); have := growth m j; omega

theorem short {m i : Nat} (lt : i < m) :
    kind m i = .loaded := if_pos lt

theorem long (m j : Nat) : kind m (m+j) = .add (decide (j%2=1)) := by
  rw [kind,if_neg (by omega),Nat.add_sub_cancel_left]

theorem first (m : Nat) : kind m m = .add false := by rw [kind,if_neg (by omega),Nat.sub_self];rfl

theorem step {m i : Nat} {b : Bool} (h : kind m i = .add b) : kind m (i+1) = .add (!b) := by
  have ge : m ≤ i := by
    rcases Nat.lt_or_ge i m with a|a
    · rw [short a] at h; contradiction
    exact a
  rw [kind,if_neg (by omega)] at h ⊢
  cases b <;> simp at * <;> omega

theorem before {m i : Nat} (lt : i < m) (k : Nat) :
    gap (kind m i) (kind m (i+1)) k % 8 = 0 := by
  have := unit k
  rw [short lt]
  rcases Nat.lt_or_eq_of_le (show i+1 ≤ m by omega) with h|h
  · rw [short h]
    change (128+1664*quotient k)%8=0
    omega
  · rw [h,first]
    change (128+2744*quotient k)%8=0
    omega

theorem after (b : Bool) (k : Nat) :
    gap (.add b) (.add (!b)) k % 8 = 4 := by
  have := unit k
  cases b
  · change (128+852*quotient k)%8=4
    omega
  · change (128+2476*quotient k)%8=4
    omega

theorem count {m i : Nat} (le : i ≤ m) : Dual.count (delays m) i = epoch m i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := before (by omega : i < m) (epoch m i)
    rw [Dual.count,ih (by omega),Dual.elapsed,delays,epoch]
    unfold gap at *
    omega

end Rule30.Recurrent.Append
