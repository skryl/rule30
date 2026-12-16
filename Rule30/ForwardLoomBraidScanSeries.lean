import Rule30.ForwardLoomBraidScanShift

/-! A single initial control half-line supports any number of rounds.
The new pin and mode can vary each time. All three initial bits and
the entire eastern continuation are chosen after that half-line. -/
namespace Rule30.ForwardLoom.Braid.Scan
open Routing.Op (LeftEq Pins preserve)

structure Plan where
  mode : Nat → Mode
  incoming : Nat → Bool

def Plan.apply (p : Plan) (n : Nat) := instruction (p.mode n) (p.incoming n)
def Plan.build (p : Plan) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => p.apply n (p.build (n+1) k)

def Plan.deck (p : Plan) (n : Nat) : Row := fun i =>
  if i<0 then p.build n ((-i).toNat/24+1) i else false
def Plan.seed (p : Plan) (a b c : Bool) (east : Row) : Row := fun i =>
  if i<0 then p.deck 0 i else if i<7 then (stored a b c).testBit i.toNat else east i

def Plan.pin (p : Plan) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => p.incoming k
def Plan.core (p : Plan) (a b c : Bool) : Nat → Bool × Bool
  | 0 => (a,b)
  | k+1 =>
    let v := p.core a b c k
    (high (p.mode k) v.1 v.2 (p.pin c k),low (p.mode k) v.1 v.2 (p.pin c k))

def site (k : Nat) : Int := -9*↑k
def atTurn (x : Row) (k : Nat) := view (run x (15*k)) (site k)

theorem retain (p : Plan) (n : Nat) {x y : Row} {k : Nat} (h : Pins x k y) :
    Pins (p.apply n x) (24+k) (p.apply n y) := by
  exact preserve (safe (p.mode n) (p.incoming n)) h

theorem stable (p : Plan) (n a d : Nat) (j : Int)
    (l : j<0) (u : -j≤24*↑a) (v : -j≤24*↑d) :
    p.build n a j=p.build n d j := by
  induction a generalizing n d j with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Plan.build,Plan.build]
      have h : Pins (p.build (n+1) a) (24*min a d) (p.build (n+1) d) :=
        fun i z f => ih _ _ _ f (by omega) (by omega)
      apply retain p n h j _ l
      omega

theorem installed (p : Plan) (n : Nat) :
    LeftEq (p.deck n) (p.apply n (p.deck (n+1))) := by
  intro j l
  rw [Plan.deck,if_pos l,Plan.build]
  have h : Pins (p.build (n+1) ((-j).toNat/24)) (24*((-j).toNat/24)) (p.deck (n+1)) := by
    intro a u v
    rw [Plan.deck,if_pos v]
    exact stable _ _ _ _ _ v (by omega) (by omega)
  apply retain p n h j _ l
  omega

theorem again (x : Row) (k : Nat) : atTurn x (k+1)=next (atTurn x k) := by
  funext i
  rw [atTurn,next,atTurn,view_run,view,view,view,←run_add,site,site]
  congr 1 <;> omega

theorem Plan.runAll (p : Plan) (a b c : Bool) (east : Row) (k : Nat) :
    let X := atTurn (p.seed a b c east) k
    LeftEq X (p.deck k) ∧ Holds X (p.core a b c k).1 (p.core a b c k).2 (p.pin c k) := by
  induction k with
  | zero =>
    have e (x : Row) : atTurn x 0=x := by funext i;simp [atTurn,view,site,run]
    dsimp only
    rw [e]
    refine ⟨fun _ l => if_pos l,?_⟩
    intro i l
    simp [Plan.seed,Plan.core,Plan.pin,show ¬((i:Int)<0) by omega,
      show (i:Int)<7 by omega]
  | succ k ih =>
    obtain ⟨l,h⟩ := ih
    dsimp only
    rw [again,Plan.core,Plan.pin]
    exact regenerate (m:=p.mode k) (s:=p.incoming k) (l.trans (installed p k)) h

theorem Plan.observe (p : Plan) (a b c : Bool) (east : Row) (k : Nat) :
    let X := p.seed a b c east
    run X (15*k) (site k+6)=(p.core a b c k).1 ∧
    run X (15*k) (site k+3)=(p.core a b c k).2 ∧
    run X (15*k) (site k)=p.pin c k := by
  obtain ⟨f,t,g⟩ := (p.runAll a b c east k).2.atCells
  rw [atTurn,view,Int.add_zero] at g
  exact ⟨f,t,g⟩

theorem Plan.runScan (p : Plan) (a b c : Bool) (east : Row) (k : Nat) (m : p.mode k=.scan) :
    run (p.seed a b c east) (15*k+11) (site k-1)=
      rule110 (p.core a b c k).1 (p.core a b c k).2 (p.pin c k) := by
  obtain ⟨l,h⟩ := p.runAll a b c east k
  have t := l.trans (installed p k)
  rw [Plan.apply,m] at t
  have e := output t h
  rw [atTurn,view_run,view,←run_add,show site k+ -1=site k-1 by omega] at e
  exact e

end Rule30.ForwardLoom.Braid.Scan
