import Rule30.CompassGrowthCounterRaceGateWest

/-!
Choose a rejecting input with k zero-quotient passes after
the first merge. It has enough remaining length to insert
the merged amount of a second grid of any requested size d.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
open Grid (Board firstX firstY merged)
open Rebound (digit)

def n (k d : Nat) := k+d+1
def fromBoard (k d : Nat) := Grid.board (n k d) k (k+1)
def toBoard (d : Nat) := Grid.board d d d
def large (k d : Nat) := merged (n k d) k (k+1)/3^k
def small (d : Nat) := merged d d d

theorem size (k d : Nat) : large k d=3^(Grid.high (n k d)-k)+5 := by
  have p : k≤Grid.high (n k d) := by unfold n Grid.high;omega
  have e : 3^(Grid.high (n k d)-k)*3^k=3^(Grid.high (n k d)) := by
    rw [←Nat.pow_add,Nat.sub_add_cancel p]
  have g : merged (n k d) k (k+1)=(3^(Grid.high (n k d)-k)+5)*3^k := by
    rw [merged,Grid.pile,Nat.add_mul,e,Nat.pow_succ];omega
  rw [large,g,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

theorem gap (k d : Nat) : (fromBoard k d).u=(fromBoard k d).h+6*3^k := by
  dsimp only [fromBoard,Grid.board,firstY,firstX]
  rw [Nat.pow_succ];omega

theorem room (k d : Nat) : small d+6*3^k≤large k d := by
  rw [size]
  by_cases e : d=0
  · subst d
    by_cases z : k=0
    · subst k;decide
    have p : Grid.high (n k 0)-k=k+2 := by unfold n Grid.high;omega
    have g : 3^1≤3^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show small 0=12 by rfl,p,Nat.pow_add,show (3:Nat)^2=9 by rfl]
    omega
  have p : Grid.high (n k d)-k=k+2*d+2 := by unfold n Grid.high;omega
  have a : 3^(Grid.high d)≤3^(k+2*d+1) :=
    Nat.pow_le_pow_right (by decide) (by unfold Grid.high;omega)
  have b : 3^(d+1)≤3^(k+2*d) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have c : 3^(k+1)≤3^(k+2*d) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at a b c
  rw [small,merged,Grid.pile,p,Nat.pow_add _ _ 2,show (3:Nat)^2=9 by rfl]
  omega

theorem origin (k d : Nat) :
    Grid.Pass (fromBoard k d) (firstX k) (firstY (n k d) (k+1)) 0 (large k d) 0 := by
  have e : Grid.count k (k+1)=k := by simp [Grid.count,Nat.min_eq_left (Nat.le_succ _)]
  have g := (Grid.grid (n:=n k d) (i:=k) (j:=k+1)
    (by unfold n;omega) (by unfold n;omega)).rounds (i:=k) (by omega)
  rw [e,Nat.sub_self] at g
  exact g

theorem target (d : Nat) : Grid.Pass (toBoard d) (firstX d) (firstY d d) 0 (small d) (d+1) := by
  have g := (Grid.grid (Nat.le_refl d) (Nat.le_refl d)).rounds (i:=0) (Nat.zero_le _)
  simpa only [Nat.pow_zero,Nat.div_one,Nat.sub_zero,
    show Grid.count d d=d+1 by simp [Grid.count]] using g

theorem aperture (k d : Nat) : Window (fromBoard k d) (large k d) (small d) := by
  have g := room k d
  have e := gap k d
  have p : 0<3^k := Nat.pow_pos (by decide)
  exact ⟨(origin k d).ready.room,(target d).ready.room.active,by omega,by omega⟩

theorem smallDigit (d : Nat) : digit (small d)=0 := (target d).turn.zero

theorem good (d : Nat) : (toBoard d).u≤(toBoard d).h :=
  (Grid.grid (Nat.le_refl d) (Nat.le_refl d)).order.mpr (Nat.le_refl _)

theorem lost (k d : Nat) : (fromBoard k d).h<(fromBoard k d).u := by
  have e := gap k d
  have p : 0<3^k := Nat.pow_pos (by decide)
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Gate
