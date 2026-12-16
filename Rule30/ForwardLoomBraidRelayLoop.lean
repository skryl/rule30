import Rule30.ForwardLoomBraidRelayExit

/-! A single intervention on the first emitted answer affects infinitely
many later reads on one fixed plan. The exterior can be periodic. -/
namespace Rule30.ForwardLoom.Braid.Relay
open Routing.Op (LeftEq)

def cycling : Plan := ⟨fun _ => .nor,fun _ => false⟩

theorem repetition : Periodic cycling 0 1 := ⟨by decide,fun _ _ => ⟨rfl,rfl⟩⟩

def selected (d b : Bool) (e : Row) (v : Bool) :=
  view (run (edit (run (cycling.seed d b e) 17) 2 v) 12) (-16)

theorem altered (d b : Bool) (e : Row) (v : Bool) :
    LeftEq (selected d b e v) (cycling.deck 1) ∧ Holds (selected d b e v) v false := by
  have a : LeftEq (cycling.seed d b e) (cycling.deck 0) := fun _ l => if_pos l
  have g : Holds (cycling.seed d b e) d b := by
    intro i l
    simp [Plan.seed,show ¬((i:Int)<0) by omega,show (i:Int)<15 by omega]
  exact forwarded (m:=.nor) (s:=false) (a.trans (installed cycling 0)) g v

theorem repeatPair (x : Row) (k n : Nat) (d : Bool)
    (l : LeftEq x (cycling.deck n)) (g : Holds x d false) :
    LeftEq (atTurn x (2*k)) (cycling.deck (n+2*k)) ∧ Holds (atTurn x (2*k)) d false := by
  induction k with
  | zero =>
    have f : atTurn x 0=x := by funext i;simp [atTurn,view,site,run]
    rw [Nat.mul_zero,Nat.add_zero,f]
    exact ⟨l,g⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih
    obtain ⟨u,v⟩ := regenerate (m:=.nor) (s:=false) (y:=cycling.deck (n+2*k+1))
      (a.trans (installed cycling _)) b
    obtain ⟨w,z⟩ := regenerate (m:=.nor) (s:=false) (y:=cycling.deck (n+2*k+1+1))
      (u.trans (installed cycling _)) v
    rw [show 2*(k+1)=2*k+1+1 by omega,again,again,show n+(2*k+1+1)=n+2*k+1+1 by omega]
    simp only [Mode.eval,Bool.or_false,Bool.not_not] at z
    exact ⟨w,z⟩

theorem recurrent (d b : Bool) (e : Row) (v : Bool) (k : Nat) :
    let X := edit (run (cycling.seed d b e) 17) 2 v
    run X (12+58*k) (-3-32*↑k)=v ∧
    run X (29+58*k) (-14-32*↑k)=(!v) ∧
    run X (41+58*k) (-19-32*↑k)=(!v) := by
  obtain ⟨a,g⟩ := altered d b e v
  obtain ⟨l,h⟩ := repeatPair _ k _ v a g
  have z := h.atCells.1
  obtain ⟨u,w,_⟩ := actual (m:=.nor) (s:=false) (y:=cycling.deck (1+2*k+1))
    (l.trans (installed cycling _)) h
  simp only [atTurn,selected,view_run] at z u w
  simp only [view,←run_add,site,Mode.eval,Bool.or_false] at z u w
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply Eq.trans _ z
    congr 1 <;> omega
  · apply Eq.trans _ u
    congr 1 <;> omega
  apply Eq.trans _ w
  congr 1 <;> omega

end Rule30.ForwardLoom.Braid.Relay
