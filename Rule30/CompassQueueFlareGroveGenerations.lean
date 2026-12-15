import Rule30.CompassQueueFlareGroveSweep

/-! Every old flag becomes a new flag after each complete pass.
The growing stem controls the time of the eventual phase change. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)

def rounds : Nat → Nat → Nat → Nat
  | 0,r,m => r+m
  | d+1,r,m => 2^(d+1)*r+m+rounds d (3*r) m

def half : Nat → Nat
  | 0 => 1
  | d+1 => 3*half d+1

def base (d : Nat) := rounds d 1 (2^d)+half d
def input (d : Nat) (w : Word) := stem (2*2^d)++rack w
def fuel (d : Nat) := 3*(half d+1)

theorem length (d : Nat) {w : Word} (h : w.length=2^d) :
    (input d w).length=12*2^d := by
  rw [input,List.length_append,stemLength,rackLength,h]
  omega

theorem odd (d : Nat) : 3*3^d=2*half d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [half,Nat.pow_succ,←Nat.mul_assoc,ih]
    omega

theorem generations (d r : Nat) (w : Word) :
    Path (home (stem (2*(2^d*r))++rack w)) (6*rounds d r w.length)
      (home (stem (3*(3^d*r))++rack w)) := by
  induction d generalizing r with
  | zero =>
    simp only [rounds,Nat.pow_zero,Nat.one_mul]
    exact sweep r w

  | succ d ih =>
    rw [rounds,Nat.mul_add]
    apply (sweep _ _).nextPath
    rw [show 3*(2^(d+1)*r)=2*(2^d*(3*r)) by
        rw [Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_left_comm 3 2,Nat.mul_left_comm 3 (2^d)],
      show 3^(d+1)*r=3^d*(3*r) by rw [Nat.pow_succ,Nat.mul_assoc]]
    exact ih _

theorem aligned (d : Nat) (w : Word) :
    Path (home (input d w)) (6*rounds d 1 w.length)
      (home (stem (2*half d+1)++rack w)) := by
  have g := generations d 1 w
  rw [Nat.mul_one,Nat.mul_one,odd] at g
  exact g

theorem shift (d : Nat) {w : Word} (h : w.length=2^d) :
    Path (home (input d w)) (6*base d+3)
      (side (rack w++stem (fuel d))) := by
  rw [base,←h,Nat.mul_add,Nat.add_assoc]
  apply (aligned d w).nextPath
  rw [stemAdd,List.append_assoc]
  apply (pairs _ _).nextPath
  rw [List.append_assoc,show stem 1=triple by rfl,
      show fuel d=3*half d+3 by unfold fuel;omega,stemAdd,
      ←List.append_assoc (rack w)]
  exact grow _

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
