import Rule30.ForwardLoomBraidCascadeTurn

/-! A raw input stream alone specifies the entire board. The first
five missing symbols are zeros. Each command supplies exactly one
more raw bit, with no Rule 110 values in the construction. -/
namespace Rule30.ForwardLoom.Braid.Cascade
open Routing.Op (LeftEq Pins preserve)
open Scan (rule110)
open Duplex (twice)

abbrev Plan := Nat → Bool
def Plan.apply (p : Plan) (k : Nat) := instruction (p (k+1))

def Plan.build (p : Plan) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => p.apply n (p.build (n+1) k)

def Plan.deck (p : Plan) (n : Nat) : Row := fun i =>
  if i<0 then p.build n ((-i).toNat/23+1) i else false
def site (k : Nat) : Int := -10*↑k
def atTurn (x : Row) (k : Nat) := view (run x (13*k)) (site k)

theorem retain (p : Plan) (n : Nat) {x y : Row} {k : Nat} (h : Pins x k y) :
    Pins (p.apply n x) (23+k) (p.apply n y) := by
  exact preserve (safe (p (n+1))) h

theorem stable (p : Plan) (n a d : Nat) (j : Int)
    (l : j<0) (u : -j≤23*↑a) (v : -j≤23*↑d) :
    p.build n a j=p.build n d j := by
  induction a generalizing n d j with
  | zero => omega
  | succ a ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [Plan.build,Plan.build]
      have h : Pins (p.build (n+1) a) (23*min a d) (p.build (n+1) d) :=
        fun i z f => ih _ _ _ f (by omega) (by omega)
      apply retain p n h j _ l
      omega

theorem installed (p : Plan) (n : Nat) :
    LeftEq (p.deck n) (p.apply n (p.deck (n+1))) := by
  intro j l
  rw [Plan.deck,if_pos l,Plan.build]
  have h : Pins (p.build (n+1) ((-j).toNat/23)) (23*((-j).toNat/23)) (p.deck (n+1)) := by
    intro a u v
    rw [Plan.deck,if_pos v]
    exact stable _ _ _ _ _ v (by omega) (by omega)
  apply retain p n h j _ l
  omega

theorem again (x : Row) (k : Nat) : atTurn x (k+1)=next (atTurn x k) := by
  funext i
  rw [atTurn,next,atTurn,view_run,view,view,view,←run_add,site,site]
  congr 1 <;> omega

def symbol (p : Plan) (k : Nat) := if k<5 then false else p (k-5)

theorem future (p : Plan) (k : Nat) : symbol p (k+5)=p k := by
  simp [symbol]

def board (p : Plan) (e : Row) : Row := fun i =>
  if i<0 then p.deck 0 i else if i<15 then (16529 ^^^ (p 0).toNat).testBit i.toNat else e i

def Window (x : Row) (p : Plan) (k : Nat) := Holds x
  (symbol p k) (symbol p (k+1)) (symbol p (k+2)) (symbol p (k+3)) (symbol p (k+4)) (p k)

theorem runAll (p : Plan) (e : Row) (k : Nat) :
    let x := atTurn (board p e) k
    LeftEq x (p.deck k) ∧ Window x p k := by
  induction k with
  | zero =>
    have a (x : Row) : atTurn x 0=x := by funext i;simp [atTurn,view,site,run]
    dsimp only
    rw [a]
    refine ⟨fun _ l => if_pos l,?_⟩
    intro i l
    unfold stored
    rw [show code (symbol p 0) (symbol p (0+1)) (symbol p (0+2)) (symbol p (0+3)) (symbol p (0+4))=16529 by
      change code false false false false false=16529;decide +kernel]
    change (16529 ^^^ (p 0).toNat).testBit i=board p e (0+↑i)
    simp [board,show ¬((i:Int)<0) by omega,show (i:Int)<15 by omega]
  | succ k ih =>
    obtain ⟨l,h⟩ := ih
    have g := (turn (s:=p (k+1)) (l.trans (installed p k)) h).2.2
    dsimp only
    rw [again]
    unfold Window
    rw [show k+1+4=k+5 by omega,future]
    exact g

theorem observe (p : Plan) (e : Row) (k : Nat) :
    let x := board p e
    run x (13*k) (site k)=(!p k) ∧
    run x (13*k+9) (site k+1)=rule110 (symbol p (k+3)) (symbol p (k+4)) (p k) ∧
    run x (13*k+13) (site k+5)=
      twice (symbol p (k+1)) (symbol p (k+2)) (symbol p (k+3)) (symbol p (k+4)) (p k) := by
  obtain ⟨l,h⟩ := runAll p e k
  have i := Holds.pin h
  obtain ⟨u,v,_⟩ := turn (s:=p (k+1)) (l.trans (installed p k)) h
  rw [atTurn,view,Int.add_zero] at i
  rw [atTurn,view_run,view,←run_add] at u v
  exact ⟨i,u,v⟩

end Rule30.ForwardLoom.Braid.Cascade
