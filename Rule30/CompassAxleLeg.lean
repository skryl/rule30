import Rule30.ForwardRhythmLoad
import Rule30.CompassWinchMotion

/-!
The two active displacements of an Axle clock are measured in
units of 196 and 392. The third walker
is at zero between cycles. Each leg ends at a first origin return.
Only the finite fractional part is needed to branch on parity.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Axle

open Queue (budget)
open ForwardLocal (Steps steps Home)

def move (x v : Int) (t : Nat) := x+v*t

def Back (x v : Int) (t : Nat) := Home (-v) 0 x t

def gate (P : Nat) (c x : Int) := x%(c*↑P*2)=0

def large (F : Nat) : Int := 196*↑F
def small (V : Nat) : Int := 392*↑V

variable {x v c : Int} {P F V t u : Nat}

theorem motion (x v : Int) (t : Nat) : Steps v x t (move x v t) := steps ..

theorem Back.unique (h : Back x v t) (g : Back x v u) : t=u := Home.unique h g

theorem back (h : 0<v) (e : x=v*↑t) : Back x v t :=
  ForwardRhythm.returnTo (by omega) (Nat.zero_le _) (by simp [e,Int.neg_mul];omega)

theorem even (c : Int) (P u : Nat) : gate P c (c*↑(8*u*P)) := by
  rw [gate,←Int.dvd_iff_emod_eq_zero]
  refine ⟨4*↑u,?_⟩
  simp only [Int.natCast_mul]
  change c*(8*↑u*↑P)=c*↑P*2*(4*↑u)
  rw [show (8:Int)=2*4 from rfl]
  ac_rfl

theorem odd (p : 0<P) (h : 0<c) {u : Nat} (e : u%2=1) :
    ¬gate P c (c*↑(u*P)) := by
  rw [gate,←Int.dvd_iff_emod_eq_zero,Int.natCast_mul,Int.mul_comm (u:Int),
    ←Int.mul_assoc,Int.mul_dvd_mul_iff_left (Int.ne_of_gt (Int.mul_pos h (by omega))),
    Int.dvd_iff_emod_eq_zero]
  omega

theorem base (p : 0<P) (h : 0<c) : ¬gate P c (c*↑P) := by
  simpa only [Nat.one_mul] using odd p h (u:=1) (by decide)

theorem bigEven (c : Int) (P u : Nat) : gate P c (c*↑(8*(u*P))) := by
  rw [←Nat.mul_assoc]
  exact even ..

theorem positive (d : Nat) : 0<budget d 1 := ForwardLocal.less d (Nat.zero_lt_one)
end Rule30.Rotor.Front.Pair.Compass.Axle
