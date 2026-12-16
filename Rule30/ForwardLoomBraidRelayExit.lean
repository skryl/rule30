import Rule30.ForwardLoomBraidRelayPeriod

/-! After any chosen number of regenerations the next read can feed
the stationary Intake receiver. Its detector guarantee begins at the
arrival tick. Earlier motion can have independent gaps at that site. -/
namespace Rule30.ForwardLoom.Braid.Relay
open Routing.Op (LeftEq)

def Plan.before (p : Plan) (y : Row) (n : Nat) : Nat → Row
  | 0 => y
  | k+1 => p.apply n (p.before y (n+1) k)

theorem plus (x : Row) (k : Nat) : atTurn x (k+1)=atTurn (next x) k := by
  funext i
  rw [atTurn,atTurn,next,view_run,view,view,view,←run_add,site,site]
  congr 1 <;> omega

theorem Plan.follow (p : Plan) (d b : Bool) {x y : Row} (n k : Nat)
    (l : LeftEq x (p.before y n k)) (h : Holds x (p.memory d b n) (p.pin b n)) :
    LeftEq (atTurn x k) y ∧
      Holds (atTurn x k) (p.memory d b (n+k)) (p.pin b (n+k)) := by
  induction k generalizing x n with
  | zero =>
    have e : atTurn x 0=x := by funext i;simp [atTurn,view,site,run]
    rw [e]
    exact ⟨l,h⟩
  | succ k ih =>
    obtain ⟨v,g⟩ := regenerate (m:=p.mode n) (s:=p.incoming n)
      (y:=p.before y (n+1) k) l h
    rw [plus,show n+(k+1)=n+1+k by omega]
    exact ih _ v g

def Plan.outlet (p : Plan) (w : Seam.Word) (k : Nat) : Row :=
  p.before ((readGate (p.mode k)).load (Intake.inlet 12 w)) 0 k
def Plan.entry (p : Plan) (w : Seam.Word) (k : Nat) (d b : Bool) (east : Row) : Row :=
  fun i => if i<0 then p.outlet w k i else if i<15 then (stored d b).testBit i.toNat else east i
def arrival (x : Row) (k : Nat) :=
  view (run x (29*k+17)) (site k-117)

theorem Plan.deliver (p : Plan) (w : Seam.Word) (k : Nat) (d b : Bool) (east : Row) :
    Intake.Prepared (arrival (p.entry w k d b east) k) 12 (p.memory d b (k+1)) false w := by
  let x := p.entry w k d b east
  let y := (readGate (p.mode k)).load (Intake.inlet 12 w)
  have h : Holds x d b := by
    intro i l
    simp [x,Plan.entry,show ¬((i:Int)<0) by omega,show (i:Int)<15 by omega]
  obtain ⟨l,g⟩ := p.follow d b (x:=x) (y:=y) 0 k (fun _ u => if_pos u) h
  rw [Nat.zero_add] at g
  obtain ⟨v,r⟩ := read (m:=p.mode k) (y:=Intake.inlet 12 w) l g
  have z : arrival x k=view (readRow (atTurn x k)) (-111) := by
    funext i
    rw [arrival,readRow,atTurn,view_run,view,view,view,view,←run_add]
    congr 1 <;> omega
  rw [show p.entry w k d b east=x by rfl,z]
  exact Intake.behind v r

theorem Plan.alarm (p : Plan) (w : Seam.Word) (k : Nat) (d b : Bool) (east : Row) :
    Halts CTS.next Seam.marked (Rejoin.source (p.memory d b (k+1)) w) ↔
      Seam.doubleLow (arrival (p.entry w k d b east) k) := by
  have h := (p.deliver w k d b east).alarm.1
  rw [show evaluate 12 (p.memory d b (k+1)) false=p.memory d b (k+1) by
    cases p.memory d b (k+1) <;> decide] at h
  exact h

end Rule30.ForwardLoom.Braid.Relay
