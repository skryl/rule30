import Rule30.ForwardLoomBraidCascadeRoute

/-! The first two contact values can be assigned independently.
If the last site keeps its normal high, both the moving station
and all subsequent western controls are restored. The exterior
may differ. All later readouts return to the programmed stream. -/
namespace Rule30.ForwardLoom.Braid.Cascade
open Routing.Op (LeftEq)
open Scan (rule110)
open Duplex (twice)

def resumed (p : Plan) (e : Row) (k : Nat) (u v : Bool) :=
  fired (atTurn (board p e) (k+2)) u v true

theorem restored (p : Plan) (e : Row) (k : Nat) (t : Trigger p k) (u v : Bool) :
    let x := resumed p e k u v
    LeftEq x (p.deck (k+5)) ∧ Window x p (k+5) := by
  obtain ⟨_,_,_,_,l,h⟩ := contact p e k t u v true
  refine ⟨l,?_⟩
  obtain ⟨a,b,c,d,f⟩ := t
  unfold Window Holds
  rw [show k+5+1=k+1+5 by omega,show k+5+2=k+2+5 by omega,
    show k+5+3=k+3+5 by omega,show k+5+4=k+4+5 by omega,
    future,future,future,future,future,a,b,c,d,f,stored,
    show code false false false true false=10129 by decide +kernel]
  exact h

theorem continueAll (p : Plan) (e : Row) (k : Nat) (t : Trigger p k) (u v : Bool) (n : Nat) :
    let x := atTurn (resumed p e k u v) n
    LeftEq x (p.deck (k+5+n)) ∧ Window x p (k+5+n) := by
  induction n with
  | zero =>
    have a (x : Row) : atTurn x 0=x := by funext i;simp [atTurn,view,site,run]
    dsimp only
    rw [a]
    exact restored p e k t u v
  | succ n ih =>
    obtain ⟨l,h⟩ := ih
    have g := (turn (s:=p (k+5+n+1)) (l.trans (installed p (k+5+n))) h).2.2
    dsimp only
    rw [again]
    unfold Window
    rw [show k+5+(n+1)+4=k+5+n+5 by omega,future]
    exact g

theorem continueOutput (p : Plan) (e : Row) (k : Nat) (t : Trigger p k) (u v : Bool) (n : Nat) :
    let x := atTurn (resumed p e k u v) n
    run x 9 1=rule110 (p (k+n+3)) (p (k+n+4)) (p (k+n+5)) ∧
    run x 13 5=twice (p (k+n+1)) (p (k+n+2)) (p (k+n+3)) (p (k+n+4)) (p (k+n+5)) := by
  obtain ⟨l,h⟩ := continueAll p e k t u v n
  obtain ⟨a,b,_⟩ := turn (s:=p (k+5+n+1)) (l.trans (installed p (k+5+n))) h
  rw [show k+5+n+3=k+n+3+5 by omega,show k+5+n+4=k+n+4+5 by omega,
    future,future,show k+5+n=k+n+5 by omega] at a
  rw [show k+5+n+1=k+n+1+5 by omega,show k+5+n+2=k+n+2+5 by omega,
    show k+5+n+3=k+n+3+5 by omega,show k+5+n+4=k+n+4+5 by omega,
    future,future,future,future,show k+5+n=k+n+5 by omega] at b
  exact ⟨a,b⟩

end Rule30.ForwardLoom.Braid.Cascade
