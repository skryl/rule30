import Rule30.TwoSixLogSupport
import Rule30.TwoRayBoundary

/-!
On the expanding finite support, half the width (rounded down)
advances by one at each tick. At ray j only its value modulo
2^(j+1) matters. Sampling that ray at a compensating future
residue therefore gives the same answer on every row of an orbit.
-/
namespace Rule30.Two.Six.Pilot
open Ray.Field (Board Calibrated)
open Log (after_add)
open Arithmetic (Tape)

def wait (q n : Nat) := 2^n-q%2^n

def project (s : Board) (n : Nat) := s.after (wait (s.width/2) n)

def read (s : Board) : Tape := fun i => (project s (i+1)).read i

theorem wait_bounds (q n : Nat) : 0<wait q n ∧ wait q n≤2^n :=
  ⟨Nat.sub_pos_of_lt (Nat.mod_lt _ (Nat.two_pow_pos n)),Nat.sub_le _ _⟩

theorem aligned (q n : Nat) : (q+wait q n)%2^n=0 := by
  rw [Nat.add_mod, Nat.add_mod_mod, wait, Nat.add_sub_of_le (Nat.le_of_lt
    (Nat.mod_lt q (Nat.two_pow_pos n))), Nat.mod_self]

theorem residue {a b n : Nat} (h : (a+b)%2^n=0) : b%2^n=wait a n%2^n := by
  have u := aligned a n
  have p := Nat.mod_lt a (Nat.two_pow_pos n)
  have q := Nat.mod_lt b (Nat.two_pow_pos n)
  have r := Nat.mod_lt (wait a n) (Nat.two_pow_pos n)
  rw [Nat.add_mod] at h u
  by_cases e : a%2^n+b%2^n<2^n
  · rw [Nat.mod_eq_of_lt e] at h
    rw [show a%2^n=0 by omega,Nat.zero_add,Nat.mod_eq_of_lt r] at u
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at h
  by_cases f : a%2^n+wait a n%2^n<2^n
  · rw [Nat.mod_eq_of_lt f] at u;omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at u
  omega

variable {s : Board} {i n : Nat}

theorem reduce (h : Calibrated s) (l : i<n) (t : Nat) :
    (s.after t).read i=(s.after (t%2^n)).read i := by
  rw [Board.read,h.stable,Board.read,h.stable]
  have u := h.rays.right n (t%2^n) (t/2^n) (h.rays.earlier l)
  rw [Nat.one_mul,Nat.mod_add_div] at u
  exact u

theorem projected (h : Calibrated s) (l : i<n) :
    (project s n).read i=read s i := by
  have u := Nat.pow_dvd_pow 2 (show i+1≤n from l)
  have e := aligned (s.width/2) n
  have g := congrArg (fun t => t%2^(i+1)) e
  dsimp only at g
  rw [Nat.mod_mod_of_dvd _ u,Nat.zero_mod] at g
  rw [read,project,project,reduce h (Nat.lt_succ_self _),
    reduce h (Nat.lt_succ_self _) (wait _ (i+1)),residue g]

theorem invariant (h : Calibrated s) (t : Nat) : read (s.after t)=read s := by
  funext i
  have e : (s.after t).width/2=s.width/2+t := by simp only [Board.after];omega
  rw [read,read,project,project,e,after_add,reduce h (Nat.lt_succ_self i),
    reduce h (Nat.lt_succ_self i) (wait (s.width/2) (i+1))]
  rw [residue (show (s.width/2+(t+wait (s.width/2+t) (i+1)))%2^(i+1)=0 by
    rw [←Nat.add_assoc,aligned])]

end Rule30.Two.Six.Pilot
