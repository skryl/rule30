import Rule30.GridRevisitClockRailParityRun

/-!
An entire program of fixed-width literal words on one Rule 30 row.
The only variable input site is the initial parity digit. The upper
part of the count starts at zero. The unbounded result and its true
parity both reach the final rail without further tests.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

def install (s : Nat) (x : Tape) (a : Bool) : Row := fun i =>
  if i≤(↑s:Int)-3 then Renew.adapter .flip x (↑s-3-i).toNat
  else if i=↑s-2 then a else false

def board (s : Nat) (v : List Op) (a : Bool) := install s (stock v) a

variable {v w : List Op} {a : Bool} {s : Nat}

theorem origin (s : Nat) (x : Tape) (a : Bool) : install s x a (↑s-2)=a := by
  rw [install,if_neg (by omega),if_pos rfl]

theorem shared (s : Nat) (x : Tape) (a b : Bool) (i : Int) (h : i≠↑s-2) :
    install s x a i=install s x b i := by simp [install,h]

theorem installed (s : Nat) (x : Tape) (a : Bool) (r : Nat) :
    drop (snapshot (install s x a) (s+r)) (r+3)=Renew.adapter .flip x := by
  funext j
  rw [drop,snapshot,install,if_pos (by omega),
    show (↑s-3-(↑(s+r:Nat)-↑(r+3+j:Nat)):Int).toNat=j by omega]

theorem boot (s : Nat) (x : Tape) (a : Bool) (r : Nat) :
    Active (steps (snapshot (install s x a) (s+r)) 4) (r+22) a.toNat x := by
  have e : snapshot (install s x a) (s+r) (r+2)=a := by
    rw [snapshot,show (↑(s+r:Nat)-↑(r+2:Nat):Int)=↑s-2 by omega,origin]
  obtain ⟨u,t⟩ := Renew.release (n:=r+2) (by omega) (installed s x a r)
  rw [e] at u
  cases a <;> exact ⟨by omega,u,t⟩

theorem through (s : Nat) (h : Safe a.toNat v) (x : Tape) (r : Nat) :
    Active (steps (snapshot (install s (code v x) a) (s+r)) (4+645*v.length))
      (r+22+905*v.length) (value a.toNat v) x := by
  rw [steps_add]
  exact execute (boot _ _ _ _) h

theorem delivers (s : Nat) (h : Safe a.toNat v) :
    Cap.Line (board s v a) s (22+905*v.length) (4+645*v.length) 11
      (value a.toNat v/2) (even (value a.toNat v)) := by
  have d (r : Nat) : drop (snapshot (board s v a) (s+r)) (r+(22+905*v.length))=idle 11 := by
    rw [board,show r+(22+905*v.length)=r+3+19+905*v.length by omega,Rec.split,Rec.split,
      installed,Renew.adapter,Rec.tail,tail]
  refine ⟨⟨?_,11,d⟩,d⟩
  intro r
  have g := through s h Race.tail r
  rw [code_stock] at g
  rw [←Nat.add_assoc]
  exact g

theorem after (s : Nat) (h : Safe a.toNat v) (w : List Op) (r : Nat) :
    Active (steps (snapshot (board s (v++w) a) (s+r)) (4+645*v.length))
      (r+22+905*v.length) (value a.toNat v) (stock w) := by
  rw [board,←code_stock, handoff,code_stock w]
  exact through _ h _ _

end Rule30.Grid.Revisit.ClockRail.Parity
