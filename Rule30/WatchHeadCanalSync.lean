import Rule30.WatchHeadCanalGridWindow

/-! A fixed pair of geometric scales for all phase-one tests.
The first scale advances by six binary places per pair. The
second advances by three for the compulsory zero append. Neither
scale uses the inspected bits. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
open Compass.Pulse (Word)
open Age.Writes (prior prog)

def wait : Nat → Nat → Nat → Nat
  | a,b,0 => 2^a+4*2^b
  | a,b,j+1 => 25*2^a+4*2^b+wait (a+6) (b+3) j

def strobe (m j : Nat) := wait 0 (6*m) j
def time (m j : Nat) := 26*strobe m j

theorem longer (a b j : Nat) : wait a b j<wait a b (j+1) := by
  induction j generalizing a b with
  | zero => rw [wait,wait];have := Nat.two_pow_pos a;omega
  | succ j ih =>
    have h := ih (a+6) (b+3)
    rw [wait,wait]
    omega

theorem later (m : Nat) {i j : Nat} (l : i<j) : time m i<time m j := by
  unfold time strobe
  induction j with
  | zero => omega
  | succ j ih =>
    have p := longer 0 (6*m) j
    by_cases e : i=j
    · subst i;omega
    have := ih (by omega)
    omega

theorem order (m : Nat) {i j : Nat} (l : i≤j) : time m i≤time m j := by
  rcases Nat.eq_or_lt_of_le l with rfl|h
  · exact Nat.le_refl _
  exact Nat.le_of_lt (later m h)

theorem span (k b j : Nat) : Latch.Scan.span prog (6*k) b (prior j)=wait (6*k) b j := by
  induction j generalizing k b with
  | zero =>
    have h : production prog (6*k) true=[false] := by
      have e : (phase prog (6*k)).val=0 := by change 6*k/3%2=0;omega
      change (if (phase prog (6*k)).val=0 then [false] else [true])=_
      rw [e,if_pos rfl]
    rw [prior,Latch.Scan.span]
    simp only [h,Latch.Scan.span,skip,if_true,Nat.add_zero,show body [false]=4 by decide,
      wait,Nat.mul_comm (2^b)]
  | succ j ih =>
    have h : production prog (6*k) true=[false] := by
      have e : (phase prog (6*k)).val=0 := by change 6*k/3%2=0;omega
      change (if (phase prog (6*k)).val=0 then [false] else [true])=_
      rw [e,if_pos rfl]
    have g : production prog (6*k+3) false=[] := rfl
    rw [prior,Latch.Scan.span]
    simp only [h,Latch.Scan.span,g,List.length_nil,List.length_cons,Nat.mul_one,Nat.mul_zero,
      Nat.add_zero,show body [false]=4 by decide,show body []=0 by decide,
      show 6*k+3+3=6*(k+1) by omega,ih]
    rw [wait,skip,skip,Nat.pow_succ 2 (6*k+3),Nat.pow_add 2 (6*k) 3,show 6*(k+1)=6*k+6 by omega,
      Nat.mul_comm (2^b)]
    simp only [if_true,if_false,Bool.false_eq_true,Nat.pow_add 2 (6*k) 3]
    omega

theorem elapsed (m j : Nat) :
    Latch.Scan.span prog 0 (6*m) (prior j)=strobe m j := span 0 (6*m) j

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sync
