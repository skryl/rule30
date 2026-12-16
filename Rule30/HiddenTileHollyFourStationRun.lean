import Rule30.HiddenTileHollyFourStationTurn

/-! The turn consumes the same amount of western program as its
duration. Every prescribed sequence of N and C instructions can
therefore drive one trajectory for arbitrarily many turns. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station
open Fir (view)
open Routing.Op (LeftEq)

abbrev Program := Nat → Op
def maps (p : Program) : Feed := fun k => next (p k)
def build (p : Program) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => circuit (p n) (build p (n+1) k)

def deck (p : Program) (n : Nat) : Row := fun j =>
  if j<0 then build p n ((-j).toNat/69537+1) j else false

def Ready (x : Row) (p : Program) (n : Nat) (i : Value) := Packet x (deck p n) i
def intervention (x : Row) (k : Nat) := patch (orbit x k)

variable {x y : Row} {i : Value} {j : Int} {p : Program} {n : Nat}

theorem outletSame (o : Op) (l : j<0) (h : ∀a,j+9348≤a → a<0 → x a=y a) :
    outlet o x j=outlet o y j := by
  have p : guard 431285=true := by have z:=advanceSafe;simpa [advance] using z
  rw [outlet,outlet,supply,supply]
  apply batchSame _ inSafe.1 l
  intro a b c
  change j+19*↑(35:Nat)≤a at b
  apply batchSame _ inSafe.2 c
  intro e f g
  change a+19*↑(32:Nat)≤e at f
  rw [Ring.setup,Ring.setup,carry,carry]
  apply batchSame _ (by simp [p]) g
  rw [List.length_replicate]
  intro i k m
  rw [Ring.finish,Ring.finish,carry,carry]
  apply batchSame _ (by simp [p]) m
  rw [List.length_replicate]
  intro n q r
  rw [Ring.circuit,Ring.circuit]
  apply batchSame _ Ring.safe.1 r
  intro a' b' c'
  change n+19*↑(47:Nat)≤a' at b'
  apply batchSame _ Ring.safe.2 c'
  intro e' f' g'
  change a'+19*↑(36:Nat)≤e' at f'
  rw [back,back]
  apply batchSame _ outSafe g'
  intro i' k' m'
  change e'+19*↑(28:Nat)≤i' at k'
  rw [endTape,endTape]
  apply loadSame _ m'
  rw [afterCost]
  intro n' u' v'
  have z : Ring.startSteps o+(if o then 297 else 289)=298 := by cases o <;> decide
  exact h _ (by omega) v'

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
    apply loadSame beforeGate e
    rw [beforeCost]
    intro k v w
    apply outletSame _ w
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

theorem Ready.alter (g : Ready x p n i) (k : Nat) :
    Ready (run (intervention x k) 5525) p (n+k+1)
      (next (p (n+k)) (edited (state (maps p) n i k))) :=
  (g.after k).round.altered

end Rule30.HiddenTile.Holly.Home.Four.Station
