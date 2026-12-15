import Rule30.HiddenTileHollyToggleTurn

/-! The turn consumes the same amount of western program as its
duration. Every prescribed list of Boolean tables can
therefore drive one trajectory for arbitrarily many turns. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle
open Fir (view)
open Hub (shift replace)
open Routing.Op (LeftEq)

abbrev Program := Nat → Op
def maps (p : Program) : Feed := fun k => next (p k)
def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => circuit (p n) (build p (n+1) k)

def deck (p : Program) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/69537+1) j else false

def Ready (x : Row) (p : Program) (n : Nat) (i : Value) := Packet x (deck p n) i
def change (x : Row) (k : Nat) (v : Bool) :=
  replace (run (orbit x k) 66987) 1184 v

variable {x y : Row} {i : Value} {j : Int} {p : Program} {n : Nat}

theorem same (o : Op) (l : j<0) (h : ∀a,j+69537≤a → a<0 → x a=y a) :
    circuit o x j=circuit o y j := by
  rw [circuit,circuit,Launch,Launch]
  apply batchSame send outgoing l
  intro a b _
  change j+19*↑(25:Nat)≤a at b
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t u _
    rw [view,view]
    apply armSame 5752
    intro s q r
    apply batchSame land incoming r
    intro c d e
    change s+19*↑(7:Nat)≤c at d
    rw [stage,stage]
    apply loadSame (beforeGate o) e
    rw [beforeCost]
    intro k v w
    rw [outlet,outlet,gate,gate]
    apply batchSame _ guards.1 w
    intro z f g
    change k+19*↑(10:Nat)≤z at f
    apply batchSame [338699] (by simp [guards.2.1]) g
    intro i s' z'
    change z+19*↑(1:Nat)≤i at s'
    apply batchSame _ guards.2.2 z'
    intro j' l' r'
    change i+19*↑(7:Nat)≤j' at l'
    apply loadSame afterGate r'
    rw [afterCost]
    intro a' b' c'
    exact h _ (by omega) c'
  rfl

theorem stable (p : Program) (n a b : Nat) (j : Int)
    (l : j<0) (u : -j≤69537*↑a) (v : -j≤69537*↑b) :
    build p n a j=build p n b j := by
  induction a generalizing n b j with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [build,build]
      exact same _ l (fun _ _ q => ih _ _ _ q (by omega) (by omega))

theorem installed (p : Program) (n : Nat) : LeftEq (deck p n) (circuit (p n) (deck p (n+1))) := by
  intro i hi
  rw [deck,if_pos hi,build]
  apply same _ hi
  intro k l q
  rw [deck,if_pos q]
  exact stable _ _ _ _ _ q (by omega) (by omega)

theorem initial (p : Program) (i : Value) : Ready (pack (deck p 0) i) p 0 i := Holly.packed _ _

theorem Ready.round (g : Ready x p n i) : Round x i (p n) (deck p (n+1)) :=
  ⟨g.base.trans (installed p n),g.word⟩

theorem Ready.advance (g : Ready x p n i) :
    Ready (run x period) p (n+1) (next (p n) i) := g.round.returns

theorem Ready.after (g : Ready x p n i) (k : Nat) :
    Ready (orbit x k) p (n+k) (state (maps p) n i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [orbit,Nat.mul_succ,run_add,state]
    exact ih.advance

theorem Ready.write (g : Ready x p n i) (k : Nat) (v : Bool) :
    Ready (run (change x k v) 2550) p (n+k+1) (shift (state (maps p) n i k) v) :=
  (g.after k).round.write v

end Rule30.HiddenTile.Holly.Home.Toggle
