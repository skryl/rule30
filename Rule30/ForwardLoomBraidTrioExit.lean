import Rule30.ForwardLoomBraidTrioPeriod

/-! After any chosen number of regenerations the next read can feed
the stationary Intake receiver. Its detector guarantee begins at the
arrival tick. Earlier motion can have independent gaps at that site. -/
namespace Rule30.ForwardLoom.Braid.Trio
open Routing.Op (LeftEq)

def Plan.before (p : Plan) (y : Row) (n : Nat) : Nat → Row
  | 0 => y
  | k+1 => p.apply n (p.before y (n+1) k)

theorem plus (x : Row) (k : Nat) : atTurn x (k+1)=atTurn (next x) k := by
  funext i
  rw [atTurn,atTurn,next,view_run,view,view,view,←run_add,site,site]
  congr 1 <;> omega

theorem Plan.follow (p : Plan) (a b c : Bool) {x y : Row} (n k : Nat)
    (l : LeftEq x (p.before y n k)) (h : Holds x (p.memory a b c n) (p.middle b n) (p.pin c n)) :
    LeftEq (atTurn x k) y ∧
      Holds (atTurn x k) (p.memory a b c (n+k)) (p.middle b (n+k)) (p.pin c (n+k)) := by
  induction k generalizing x n with
  | zero =>
    have e : atTurn x 0=x := by funext i;simp [atTurn,view,site,run]
    rw [e]
    exact ⟨l,h⟩
  | succ k ih =>
    obtain ⟨v,g⟩ := regenerate (m:=p.mode n) (p:=p.side n) (s:=p.incoming n)
      (y:=p.before y (n+1) k) l h
    rw [plus,show n+(k+1)=n+1+k by omega]
    exact ih _ v g

def Plan.outlet (p : Plan) (w : Seam.Word) (k : Nat) : Row :=
  p.before ((readGate (p.mode k) (p.side k)).load (Intake.inlet 12 w)) 0 k
def Plan.entry (p : Plan) (w : Seam.Word) (k : Nat) (a b c : Bool) (east : Row) : Row :=
  fun i => if i<0 then p.outlet w k i else if i<11 then (stored a b c).testBit i.toNat else east i
def arrival (x : Row) (k : Nat) :=
  view (run x (27*k+15)) (site k-118)

theorem Plan.deliver (p : Plan) (w : Seam.Word) (k : Nat) (a b c : Bool) (east : Row) :
    Intake.Prepared (arrival (p.entry w k a b c east) k) 12 (p.memory a b c (k+1)) (p.side k) w := by
  let x := p.entry w k a b c east
  let y := (readGate (p.mode k) (p.side k)).load (Intake.inlet 12 w)
  have h : Holds x a b c := by
    intro i l
    simp [x,Plan.entry,show ¬((i:Int)<0) by omega,show (i:Int)<11 by omega]
  obtain ⟨l,g⟩ := p.follow a b c (x:=x) (y:=y) 0 k (fun _ u => if_pos u) h
  rw [Nat.zero_add] at g
  obtain ⟨v,r⟩ := read (m:=p.mode k) (p:=p.side k) (y:=Intake.inlet 12 w) l g
  have z : arrival x k=view (readRow (atTurn x k)) (-111) := by
    funext i
    rw [arrival,readRow,atTurn,view_run,view,view,view,view,←run_add]
    congr 1 <;> omega
  rw [show p.entry w k a b c east=x by rfl,z]
  exact Intake.behind v r

theorem Plan.alarm (p : Plan) (w : Seam.Word) (k : Nat) (a b c : Bool) (east : Row) :
    Halts CTS.next Seam.marked (Rejoin.source (p.memory a b c (k+1)) w) ↔
      Seam.doubleLow (arrival (p.entry w k a b c east) k) := by
  have h := (p.deliver w k a b c east).alarm.1
  rw [show evaluate 12 (p.memory a b c (k+1)) (p.side k)=p.memory a b c (k+1) by
    cases p.memory a b c (k+1) <;> cases p.side k <;> decide] at h
  exact h

end Rule30.ForwardLoom.Braid.Trio
