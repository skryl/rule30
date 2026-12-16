import Rule30.ForwardLoomBraidRelayPins

/-! A single initial control half-line supports any number of rounds.
The next pin and mode can vary each time. Both initial data bits and
the entire eastern continuation are chosen after that half-line. -/
namespace Rule30.ForwardLoom.Braid.Relay
open Routing.Op (LeftEq Pins preserve)

structure Plan where
  mode : Nat → Mode
  incoming : Nat → Bool

def Plan.apply (p : Plan) (n : Nat) := instruction (p.mode n) (p.incoming n)
def Plan.build (p : Plan) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => p.apply n (p.build (n+1) k)

def Plan.deck (p : Plan) (n : Nat) : Row := fun i =>
  if i<0 then p.build n ((-i).toNat/45+1) i else false
def Plan.seed (p : Plan) (d b : Bool) (east : Row) : Row := fun i =>
  if i<0 then p.deck 0 i else if i<15 then (stored d b).testBit i.toNat else east i

def Plan.pin (p : Plan) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => p.incoming k
def Plan.memory (p : Plan) (d b : Bool) : Nat → Bool
  | 0 => d
  | k+1 => (p.mode k).eval (p.memory d b k) (p.pin b k)

def site (k : Nat) : Int := -16*↑k
def atTurn (x : Row) (k : Nat) := view (run x (29*k)) (site k)

theorem retain (p : Plan) (n : Nat) {x y : Row} {k : Nat} (h : Pins x k y) :
    Pins (p.apply n x) (45+k) (p.apply n y) := by
  have r := preserve (safeRead (p.mode n)) (preserve (safeWrite (p.incoming n)) h)
  rw [show (readGate (p.mode n)).width=23 by cases p.mode n <;> rfl,
      show (rebuild (p.incoming n)).width=22 by rfl,←Nat.add_assoc] at r
  exact r

theorem stable (p : Plan) (n a d : Nat) (j : Int)
    (l : j<0) (u : -j≤45*↑a) (v : -j≤45*↑d) :
    p.build n a j=p.build n d j := by
  induction a generalizing n d j with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Plan.build,Plan.build]
      have h : Pins (p.build (n+1) a) (45*min a d) (p.build (n+1) d) :=
        fun i z f => ih _ _ _ f (by omega) (by omega)
      apply retain p n h j _ l
      omega

theorem installed (p : Plan) (n : Nat) :
    LeftEq (p.deck n) (p.apply n (p.deck (n+1))) := by
  intro j l
  rw [Plan.deck,if_pos l,Plan.build]
  have h : Pins (p.build (n+1) ((-j).toNat/45)) (45*((-j).toNat/45)) (p.deck (n+1)) := by
    intro a u v
    rw [Plan.deck,if_pos v]
    exact stable _ _ _ _ _ v (by omega) (by omega)
  apply retain p n h j _ l
  omega

theorem again (x : Row) (k : Nat) : atTurn x (k+1)=next (atTurn x k) := by
  funext i
  rw [atTurn,next,atTurn,view_run,view,view,view,←run_add,site,site]
  congr 1 <;> omega

theorem Plan.runAll (p : Plan) (d b : Bool) (east : Row) (k : Nat) :
    let X := atTurn (p.seed d b east) k
    LeftEq X (p.deck k) ∧ Holds X (p.memory d b k) (p.pin b k) := by
  induction k with
  | zero =>
    have e (x : Row) : atTurn x 0=x := by funext i;simp [atTurn,view,site,run]
    dsimp only
    rw [e]
    refine ⟨fun _ l => if_pos l,?_⟩
    intro i l
    simp [Plan.seed,Plan.memory,Plan.pin,show ¬((i:Int)<0) by omega,
      show (i:Int)<15 by omega]
  | succ k ih =>
    obtain ⟨l,h⟩ := ih
    dsimp only
    rw [again,Plan.memory,Plan.pin]
    exact regenerate (m:=p.mode k) (s:=p.incoming k) (l.trans (installed p k)) h

theorem Plan.observe (p : Plan) (d b : Bool) (east : Row) (k : Nat) :
    let X := p.seed d b east
    run X (29*k) (site k+13)=p.memory d b k ∧
    run X (29*k) (site k)=p.pin b k ∧
    run X (29*k) (site k+8)=false ∧
    run X (29*k+17) (site k+2)=p.memory d b (k+1) ∧
    run X (29*k+29) (site k-3)=p.memory d b (k+1) := by
  obtain ⟨l,h⟩ := p.runAll d b east k
  obtain ⟨f,t,g⟩ := h.atCells
  obtain ⟨j,u,_⟩ := actual (m:=p.mode k) (s:=p.incoming k) (y:=p.deck (k+1))
    (l.trans (installed p k)) h
  rw [atTurn,view,Int.add_zero] at t
  rw [atTurn,view_run,view,←run_add] at j u
  exact ⟨f,t,g,j,u⟩

end Rule30.ForwardLoom.Braid.Relay
