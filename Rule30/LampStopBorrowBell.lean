import Rule30.LampStopBorrow
import Rule30.HiddenTileRestartInverse
import Rule30.Simulation

/-!
A checkerboard interval isolates the next input while Rule 30
evaluates a local borrow. The interval grows east by at least two
sites every nine ticks. Twenty-eight ticks suffice to release the
whole next input at exactly the same sites, regardless of both
operands and everything east of them.
-/
namespace Rule30.LampStop.Borrow.Bell
open HiddenTile.Restart (Bar Past under)
open Ruler (frame)

def stock (i : Int) := decide (i%2=0)
def clock (t : Nat) := if t%2=0 then 2 else 1
def detector : Detector := ⟨-3,[false,false,true],by decide⟩

theorem fires (x : Row) :
    detector.fires x ↔ x (-3)=false ∧ x (-2)=false ∧ x (-1)=true := by
  constructor
  · exact fun h => ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩⟩
  rintro ⟨a,b,c⟩ ⟨i,hi⟩
  change i<3 at hi
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | k+3 => omega

def prepare (a b : Bool) (y : Row) : Row := fun i =>
  if i< -27 then under clock 1 28 y i else
  if i< -3 then stock i else
  if i= -3 then b else if i=0 then a else false

def Fits (x y : Row) := ∀i,i≤0 → x i=y i

structure Block (x : Row) (a b : Bool) : Prop where
  bar : Bar x 0 (-27) (-4)
  first : x 0=a
  second : x (-3)=b
  mid : x (-2)=false
  low : x (-1)=false

variable {x y : Row} {a b : Bool}

theorem block (h : Fits x (prepare a b y)) : Block x a b := by
  refine ⟨?_,h 0 (by decide),h (-3) (by decide),h (-2) (by decide),h (-1) (by decide)⟩
  intro i l u
  rw [run,h i (by omega),prepare,if_neg (by omega),if_pos (by omega)]
  rfl

theorem Block.stripe (p : Block x a b) (t : Nat) (l : t<28) :
    Bar x t (-27+↑t) (-26+↑t) := by
  have f : Bar x 9 (-18) (-2) := p.bar.grow (by decide) (by decide)
  have g : Bar x 18 (-9) 0 := f.grow (by decide) (by decide)
  have h : Bar x 27 0 2 := g.grow (by decide) (by decide)
  intro i lo hi
  by_cases e : t<9
  · simpa only [Nat.zero_add] using p.bar.move (by decide) t i lo (by omega)
  by_cases d : t<18
  · rw [show t=9+(t-9) by omega]
    exact f.move (by decide) _ i (by omega) (by omega)
  by_cases c : t<27
  · rw [show t=18+(t-18) by omega]
    exact g.move (by decide) _ i (by omega) (by omega)
  rw [show t=27 by omega]
  exact h i (by omega) (by omega)

theorem Block.strip (p : Block x a b) (t : Nat) (l : t<28) :
    HiddenTile.Strip (frame x t) (-27) 2 (clock t) := by
  intro i hi
  rw [frame,p.stripe t l _ (by omega) (by omega),clock]
  rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> split
  · rw [decide_eq_false (by omega)];rfl
  · rw [decide_eq_true (by omega)];rfl
  · rw [decide_eq_true (by omega)];rfl
  · rw [decide_eq_false (by omega)];rfl

theorem restart (h : Fits x (prepare a b y)) : Fits (run x 28) y := by
  intro i l
  refine HiddenTile.Restart.realized (j:=1) (d:=28) (t:=0) (c:=clock) (x:=x)
    ?_ ?_ i (by omega)
  · intro k hk
    rw [run,h k (by omega),prepare,if_pos (by omega)]
  intro k hk
  rw [Nat.zero_add]
  exact (block h).strip k hk

end Rule30.LampStop.Borrow.Bell
