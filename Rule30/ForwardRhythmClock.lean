import Rule30.ForwardEdge

/-!
A clock handoff involves two physical walkers. Move the first
toward the origin and the second away. Stop at the first return
of the first walker. The second now carries the next interval.
Position arguments are proof indices. The only test is zero.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (budget)
open ForwardLocal (Steps steps Home inject rate)

theorem speed (x v : Int) (l : -512≤v) (u : v≤512) :
    -1≤(x+v)/512-x/512 ∧ (x+v)/512-x/512≤1 ∧
    0≤(x+v)%512 ∧ (x+v)%512<512 := by omega

theorem origin (x : Int) : x=0 ↔ x/512=0 ∧ x%512=0 := by omega

theorem returnTo {x v : Int} {t u : Nat} (h : v≠0) (r : t≤u)
    (f : x+v*((u:Int)-t)=0) : Home v t x u := by
  induction m : u-t generalizing t x with
  | zero =>
    have k : u=t := by omega
    subst u
    simp at f
    subst x
    exact .stop
  | succ m ih =>
    apply Home.tick
    · intro z
      rw [z,Int.zero_add] at f
      exact (Int.mul_ne_zero h (by omega)) f
    refine ih (by omega) ?_ (by omega)
    rw [Int.ofNat_succ,show (u:Int)-(t+1)=u-t-1 by omega,Int.mul_sub,Int.mul_one]
    omega

def Race (d : Nat) (v w x : Int) (t : Nat) (y : Int) :=
  Home (-v) 0 x (budget d t) ∧ Steps w 0 (budget d t) y

variable {d t u : Nat} {v w x y z : Int}

theorem Race.unique (h : Race d v w x t y) (g : Race d v w x u z) : t=u ∧ y=z := by
  obtain rfl := inject d (h.1.unique g.1)
  exact ⟨rfl,h.2.exact.trans g.2.exact.symm⟩

theorem race (d t : Nat) (v w : Int) (h : v≠0) :
    Race d v w (v*budget d t) t (w*budget d t) := by
  refine ⟨returnTo (by omega) (Nat.zero_le _) ?_,?_⟩
  · simp [Int.neg_mul];omega
  simpa using steps w 0 (budget d t)

def unit (n : Nat) := 2^(3*n)
def width (d n : Nat) : Int := 8*budget d (unit n)

theorem eight (n : Nat) : unit (n+1)=8*unit n := by
  rw [unit,unit,Nat.mul_succ,Nat.pow_add 2 (3*n) 3,show 2^3=8 from rfl,Nat.mul_comm]

theorem first (d n : Nat) : Race d 1 8 (width d n) (8*unit n) (width d (n+1)) := by
  have h := race d (8*unit n) 1 8 (by decide)
  rw [width,width,eight]
  simpa [rate d 8] using h

theorem second (d n : Nat) :
    Race d 32 32 (width d (n+1)) (2*unit n) (width d (n+1)) := by
  have h := race d (2*unit n) 32 32 (by decide)
  have e : width d (n+1)=32*budget d (2*unit n) := by
    rw [width,eight,rate d 8,rate d 2];omega
  rw [e]
  exact h

end Rule30.ForwardRhythm
