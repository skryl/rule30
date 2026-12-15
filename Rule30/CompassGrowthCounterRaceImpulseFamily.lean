import Rule30.CompassGrowthCounterRaceImpulseAdvance

/-!
A square of two independent operands. The initial eastern
impulse is built from j and n alone. The stationary western
timer uses only i and n. They occupy opposite half-lines.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
open Grid (firstX firstY Board)
open Pulse (Word)
open Stop (detector)

def padding (n : Nat) := 22*firstY n n+1
def timer (n i : Nat) := 2*padding n+4*Grid.base n+4*3^i
def layout (n i j : Nat) : Layout := ⟨firstX i,firstY n j,padding n,timer n i⟩
def load (w : Word) := layout (Grid.width w) (Grid.fst w) (Grid.snd w)

variable {n i j : Nat}

theorem valid (p : i≤n) (q : j≤n) : Valid (layout n i j) := by
  have a : 3^i≤3^n := Nat.pow_le_pow_right (by decide) p
  have b : 3^j≤3^n := Nat.pow_le_pow_right (by decide) q
  refine ⟨Grid.lowFirst _ _,?_,?_,?_,?_⟩ <;>
    dsimp only [layout,padding,timer,firstY,firstX] <;> omega

theorem criterion (n i j : Nat) :
    (layout n i j).length≤(layout n i j).timer ↔ j≤i := by
  rw [←Nat.pow_le_pow_iff_right (a:=3) (n:=j) (m:=i) (by decide)]
  dsimp only [Layout.length,layout,timer,firstY]
  omega

theorem plan (p : i≤n) (q : j≤n) : Plan (layout n i j) (Grid.board n i j) := by
  have a : 3^i≤3^n := Nat.pow_le_pow_right (by decide) p
  have b : 3^j≤3^n := Nat.pow_le_pow_right (by decide) q
  refine ⟨valid p q,(Grid.grid p q).level,?_,(Grid.grid p q).order.trans (criterion n i j).symm⟩
  dsimp only [Layout.fast,Layout.delay,Layout.close,layout,timer,padding,Board.alarm,
    Grid.board,firstY,firstX,change]
  omega

theorem first (p : i≤n) (q : j≤n) :
    Visit (layout n i j) (Grid.board n i j) (firstX i) (firstY n j) (Grid.count i j+1) true :=
  ⟨plan p q,(Grid.grid p q).start,by simp [layout]⟩

theorem opened (w : Word) :
    Visit (load w) (Grid.load w) (load w).x (load w).y (Grid.count (Grid.fst w) (Grid.snd w)+1)
      true :=
  first (Grid.bounds w).1 (Grid.bounds w).2

theorem disjoint (n i j i' j' : Nat) (s : Int) :
    (s<0 → (layout n i j).initial s=(layout n i j').initial s) ∧
    (0≤s → (layout n i j).initial s=(layout n i' j).initial s) := by
  constructor
  · intro g;rw [Layout.initial,Layout.initial,if_pos g,if_pos g];rfl
  intro g
  rw [Layout.initial,Layout.initial,if_neg (by omega),if_neg (by omega)];rfl

theorem launch (w : Word) : simulation.Rel (Grid.source w) (load w).initial :=
  ⟨_,_,_,At.enter (opened w)⟩

theorem hit (p : i≤n) (q : j≤n) : detector.eventually (layout n i j).initial ↔ j≤i :=
  (valid p q).answer.trans (criterion n i j)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Impulse
