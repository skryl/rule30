import Rule30.CanalBallotRepairSeed

/-! The autonomous cyclic tag program has one terminating input
and one infinite orbit of editable generated tapes. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
open Meter.Thirteen
open Cycle (solo pair)
set_option Elab.async false

def delay (r : Nat) := if r=0 then 0 else if r=1 then 20 else 96
def date (k : Nat) :=
  if k<8 then k else if k=8 then 579 else 641+258*((k-9)/3)+delay ((k-9)%3)
def tape (x : Row) (d : Int) (k : Nat) :=
  if k<8 then first (Gate.Tag.window x d) k
  else if k=8 then eight x (d-164)
  else
    let s := d-164-82*↑((k-9)/3)
    if (k-9)%3=0 then zero x s else if (k-9)%3=1 then one x s else two x s

def read (y : Nat → Row) (d : Int) (k : Nat) := tape (y (date k)) d k

variable {x : Row} {d : Int} {p : Bool} {k n : Nat} {y : Nat → Row}

theorem increasing (k : Nat) : date k<date (k+1) := by
  unfold date delay
  repeat' first | omega | split

theorem readings (d : Int) (u v : Bool)
    (h : Show y (d-164-82*↑n) (641+258*n) u v) :
    read y d (9+3*n)=(if u then solo else pair) ∧
    read y d (10+3*n)=[!(u ^^ v)] ∧
    read y d (11+3*n)=(if u=v then solo else []) := by
  unfold read date tape
  simp only [if_neg (show ¬9+3*n<8 by omega),if_neg (show ¬10+3*n<8 by omega),
    if_neg (show ¬11+3*n<8 by omega),if_neg (show 9+3*n≠8 by omega),
    if_neg (show 10+3*n≠8 by omega),if_neg (show 11+3*n≠8 by omega),
    show (9+3*n-9)/3=n by omega,show (10+3*n-9)/3=n by omega,show (11+3*n-9)/3=n by omega,
    show (9+3*n-9)%3=0 by omega,show (10+3*n-9)%3=1 by omega,show (11+3*n-9)%3=2 by omega]
  exact h

theorem Seed.display (h : Seed x d p) (k : Nat) (c : Cycle.Covers (p,true) k) :
    read (run x) d k=(Cycle.current (p,true) k).tape := by
  by_cases e : k<8
  · rw [read,date,if_pos e,tape,if_pos e]
    exact h.boot e
  by_cases b : k=8
  · subst k;exact h.eighth
  let n := (k-9)/3
  have a : k=9+3*n ∨ k=10+3*n ∨ k=11+3*n := by unfold n;omega
  cases p
  · obtain ⟨i,j,r⟩ := readings d false false (h.endless n)
    have m := Cycle.cycle (p:=(false,true)) (by decide) n
    have t := Cycle.cycle (p:=(false,true)) (by decide) (n+1)
    rcases a with l|l|l
    · rw [l,i,show 9+3*n=Cycle.turn n+1 by unfold Cycle.turn;omega,m.2.1]
      rfl
    · rw [l,j,show 10+3*n=Cycle.turn n+2 by unfold Cycle.turn;omega,m.2.2]
      rfl
    rw [l,r,show 11+3*n=Cycle.turn (n+1) by unfold Cycle.turn;omega,t.1]
    rfl
  have q : k≤11 := c.resolve_right (by decide)
  have j := h.stop
  rw [show d-164=d-164-82*↑(0:Nat) by omega] at j
  obtain ⟨u,v,w⟩ := readings (n:=0) d true false j
  rcases show k=9 ∨ k=10 ∨ k=11 by omega with l|l|l
  · rw [l,Cycle.terminal.2.1];exact u
  · rw [l,Cycle.terminal.2.2.1];exact v
  rw [l,Cycle.terminal.2.2.2];exact w

theorem Seed.decision (h : Seed x d p) :
    (Cycle.halt (p,true) ↔ two (run x 737) (d-164)=[]) ∧
    (Cycle.halt (p,true) ↔ ∀i,¬hit (run x i) (d-164)) ∧
    (¬Cycle.halt (p,true) → First x (d-164) 737) := by
  rw [Cycle.outcome]
  cases p
  · have a := (h.input.arrive (u:=false) (v:=false) (by decide) 4).1
    rw [Gate.genuine,show d-41*↑(4:Nat)=d-164 by omega] at a
    have b := (h.endless 0).2.2
    rw [show d-164-82*↑(0:Nat)=d-164 by omega] at b
    exact ⟨iff_of_false (by decide) (by rw [b];decide),
      iff_of_false (by decide) (fun q => q _ a.1),fun _ => a⟩
  refine ⟨iff_of_true rfl h.stop.2.2,iff_of_true rfl ?_,fun e => False.elim (e rfl)⟩
  intro i
  rw [show d-164=d-41*↑(4:Nat) by omega]
  exact h.quiet 4 i

theorem simulation (h : Seed x d p) :
    (∀k, Cycle.Covers (p,true) k → read (run x) d k=(Cycle.current (p,true) k).tape) ∧
    (Cycle.halt (p,true) ↔ two (run x 737) (d-164)=[]) ∧
    (Cycle.halt (p,true) ↔ ∀i,¬hit (run x i) (d-164)) ∧
    (¬Cycle.halt (p,true) → First x (d-164) 737) :=
  ⟨h.display,h.decision⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Repair
