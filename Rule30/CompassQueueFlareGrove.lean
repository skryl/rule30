import Rule30.CompassQueueFlareFocusPath

/-! A six-phase table with arbitrarily many independent flags.
Every flag rewrites itself in each aligned generation. When the
growing prefix ends halfway round the table, the flags are tested
instead of copied. An active flag has a one in its third position. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)

def triple : Word := [true,false,false]
def chunk : Word := triple ++ triple
def expand : Word := chunk ++ triple
def flag (b : Bool) : Word := [false,!b,b,false,false,false]

def program : Program where
  size := 6
  positive := by decide
  rules i := if i.val=0 then expand else
    if i.val=1 then flag false else if i.val=2 then flag true else []

def target : Plan.Target where
  prog := program
  mark := ⟨5,by decide⟩
  width := 9
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then expand else if i.val=1 then flag false else
      if i.val=2 then flag true else ([] : Word)).length ≤ 9
    split
    · decide
    split
    · decide
    split <;> decide

abbrev Entry := Config program
def home (w : Word) : Entry := initial program w
def side (w : Word) : Entry := ⟨⟨3,by decide⟩,w⟩
def atStep := state program
def Active (s : Entry) := ¬halted s ∧ ¬target.marked s
def Path (s : Entry) (n : Nat) (z : Entry) :=
  iterateSource next s n=z ∧ ∀ i<n, Active (iterateSource next s i)

theorem Path.nextPath {x y z : Entry} {n m : Nat}
    (a : Path x n y) (b : Path y m z) : Path x (n+m) z := by
  refine ⟨by rw [plus,a.1,b.1],?_⟩
  intro i h
  by_cases q : i<n
  · exact a.2 i q
  rw [show i=n+(i-n) by omega,plus,a.1]
  exact b.2 _ (by omega)

theorem Path.empty (x : Entry) : Path x 0 x :=
  ⟨rfl,fun _ h => False.elim (by omega)⟩

theorem Path.step {x y : Entry} (a : Active x) (e : next x=y) : Path x 1 y := by
  refine ⟨e,?_⟩
  intro i h
  rw [show i=0 by omega]
  exact a

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
