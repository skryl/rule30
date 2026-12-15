import Rule30.CompassGrowthCounterRaceGridPile

/-!
The two initial numbers vary independently at each size n.
The first transfer makes a sum. Its first occupied ternary
place decides the outcome. The common high place leaves room
for all tests before the timer could interfere.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
open Rebound (digit)
open Stop (detector)

def high (n : Nat) := max (2*n) (n+2)
def base (n : Nat) := 3^(high n)
def firstX (i : Nat) := 2*3^i
def firstY (n j : Nat) := 3*base n+3*3^j
def merged (n i j : Nat) := pile (high n) i j
def board (n i j : Nat) : Board := ⟨3*base n+7*3^i,firstY n j+2*firstX i⟩

structure Fit (b : Board) (n i j x y : Nat) : Prop where
  left : i≤n
  right : j≤n
  positive : 0<y
  level : 2*x+y=b.u
  seed : digit y=0
  total : quote x y=merged n i j
  order : b.u≤b.h ↔ j≤i
  gap : b.u≤b.h+3*3^j

variable {n i j x y k : Nat} {b : Board}

theorem lowFirst (n j : Nat) : 0<firstY n j := by
  have g : 0<3^j := Nat.pow_pos (by decide)
  unfold firstY
  omega

theorem grid (l : i≤n) (r : j≤n) : Fit (board n i j) n i j (firstX i) (firstY n j) := by
  have p : 0<3^i := Nat.pow_pos (by decide)
  have u := (Nat.pow_le_pow_iff_right (a:=3) (n:=j) (m:=i) (by decide))
  refine ⟨l,r,lowFirst _ _,by simp [board,Nat.add_comm],?_,?_,?_,?_⟩
  · apply Fin.ext;dsimp [digit,firstY];omega
  · unfold quote firstX firstY merged pile base;omega
  · dsimp [board,firstX,firstY];omega
  dsimp [board,firstX,firstY];omega

theorem Fit.next (a : Fit b n i j x y) :
    Ready b 0 (merged n i j) (count i j) := by
  have p := a.left
  have q := a.right
  have e := a.total
  have s := a.level
  unfold merged at *
  apply descend (by unfold high;omega) (by unfold high;omega)
    (by unfold quote at e;omega) a.order
  intro l
  have g : 3^(j+1)≤3^(high n-i) :=
    Nat.pow_le_pow_right (by decide) (by unfold high;omega)
  rw [Nat.pow_succ] at g
  have h := a.gap
  omega

theorem Fit.start (a : Fit b n i j x y) : Ready b x y (count i j+1) := by
  have l := a.level
  exact .pass ⟨a.positive,Nat.le_of_eq l,by omega⟩ a.seed (a.total.symm ▸ a.next)

theorem Fit.date (a : Fit b n i j x y) : b.date x y=0 := by
  rw [Board.date,a.level,Nat.sub_self,Nat.mul_zero]

theorem Fit.installed (a : Fit b n i j x y) :
    simulation.Rel (root x y) b.initial := by
  have g := At.enter a.start
  rw [a.date,Board.atTick,run] at g
  exact ⟨_,g⟩

theorem Fit.realizes (a : Fit b n i j x y) :
    Halts single done (root x y) ↔ detector.eventually b.initial :=
  simulation.correct a.installed

theorem Fit.signal (a : Fit b n i j x y) : detector.eventually b.initial ↔ j≤i := by
  rw [←a.order]
  by_cases h : b.u≤b.h
  · exact iff_of_true ⟨_,(March.trace h).1⟩ h
  exact iff_of_false (March.never (by omega : b.h<b.u)) h

theorem Fit.answer (a : Fit b n i j x y) : Halts single done (root x y) ↔ j≤i :=
  a.realizes.trans a.signal

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Grid
