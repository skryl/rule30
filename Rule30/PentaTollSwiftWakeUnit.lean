import Rule30.PentaTollSwiftWake

/-!
An odd number of ticks has the same first differing digit as a single
tick. Thus the 69537-tick station and the one-tick arithmetic see the
same digit locations at every depth.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
open Ruler Transit.Front
open Rotor.Front.Pair.Compass.Pulse (dark)
set_option Elab.async false

variable {x : Row} {r : Nat → Int} {b : Int} {t : Nat}

private theorem multiple (e : frame x t=x) (n : Nat) : frame x (n*t)=x := by
  induction n with
  | zero => simp [origin]
  | succ n ih => rw [Nat.succ_mul,add,ih,e]

theorem odd {j : Int} (e : Rightmost (frame x t) x j) (n : Nat) :
    Rightmost (frame x ((2*n+1)*t)) x j := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have a := front ih t
    have c := front a t
    rw [←add,←add,←add,←Nat.add_assoc] at c
    rw [show (2*(n+1)+1)*t=(2*n+1)*t+t+t by
      rw [show 2*(n+1)+1=2*n+1+1+1 by omega,Nat.succ_mul,Nat.succ_mul]]
    have d := front e t
    rw [←add] at d
    refine ⟨?_,fun i l => (c.2 i l).trans ((d.2 i l).trans (e.2 i l))⟩
    exact (show ∀ x y z w : Bool, x≠y → y≠z → z≠w → x≠w by decide)
      _ _ _ _ c.1 d.1 e.1

theorem unit (h : Rays x 69537 r) (z : Clear x b) : Rays x 1 r := by
  intro i
  have ne : frame x (2^i)≠x := fun e => (h i).1 (congrFun (multiple e 69537) _)
  have east (j : Int) (l : j>b) : frame x (2^i) j=x j :=
    ((dark z _).2 _ l).trans (z _ l).symm
  obtain ⟨j,e⟩ := exists_rightmost ne east
  have g : Rightmost (frame x (69537*2^i)) x j := odd e 34768
  rw [Nat.one_mul,(h i).unique g]
  exact e

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake
