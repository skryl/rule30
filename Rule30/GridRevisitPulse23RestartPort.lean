import Rule30.GridRevisitPulse23Restart

/-!
A five-bit selector accepts all eight predicates on the incoming trit. A single fixed selector bit exchanges any predicate with its complement. The unread suffix is common to every branch.
-/
namespace Rule30.Grid.Revisit.Pulse23
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Restart

def body (s : Tape) := Rec.concat core.testBit 167 (fillTrace charge s)
def signal (q : Carry) := q==cold

variable {x s : Tape} {n k : Nat}

theorem restart (w : drop x n=body s) :
    Counts (passes x 26) (n+167) (signal (state x n)).toNat ∧
    drop (passes x 26) (n+167)=s := by
  obtain ⟨m,r⟩ := receiver (x:=x) (n:=n) fun i l => (congrFun w i).trans (if_pos l)
  have h : At x (n+167) (charge++train clock (mark m) (signal (state x n)).toNat) := by
    cases a : state x n <;> rw [a] at r <;> simpa [leading,signal,Twin.train] using r
  obtain ⟨a,b⟩ := h.take
  exact ⟨⟨m,b⟩, Profile.restore _ a (by rw [Rec.split,w,body,Rec.tail])⟩

structure Test where
  zero : Bool
  warm : Bool
  hot : Bool
  deriving DecidableEq

def Test.apply (p : Test) : Carry → Bool
  | .cold => p.zero
  | .warm => p.warm
  | .hot => p.hot

def Test.code (p : Test) : Nat :=
  match p with
  | ⟨false,true,true⟩ => 24
  | ⟨true,false,true⟩ => 25
  | ⟨true,true,true⟩ => 26
  | ⟨true,true,false⟩ => 27
  | ⟨true,false,false⟩ => 28
  | ⟨false,true,false⟩ => 29
  | ⟨false,false,false⟩ => 30
  | ⟨false,false,true⟩ => 31

def Test.reverse (p : Test) : Test := ⟨!p.zero,!p.warm,!p.hot⟩

theorem Test.inverting (p : Test) (q : Carry) (i : Fin 5) :
    p.reverse.apply q=(!p.apply q) ∧
    p.reverse.code.testBit i.val = if i.val=2 then !p.code.testBit i.val else p.code.testBit i.val := by
  cases p with
  | mk a b c =>
    cases a <;> cases b <;> cases c <;> cases q <;> revert i <;> decide +kernel

def Test.load (p : Test) (s : Tape) :=
  Rec.concat p.code.testBit 5 (body s)

theorem Test.select (p : Test) (z : drop x n=p.load s) :
    signal (state x (n+5))=p.apply (state x n) := by
  have e := Profile.step x n 1 5
  have h : Window x n 5 p.code.testBit := fun i l => (congrFun z i).trans (if_pos l)
  have q := e.trans (cover h [state x n])
  have a : ∀v : Carry, (walk [v] p.code.testBit 5).headD cold=cold ↔ p.apply v=true := by
    intro v
    cases p with
    | mk a b c =>
      cases a <;> cases b <;> cases c <;> cases v <;> decide +kernel
  have r := a (state x n)
  rw [←q] at r
  exact Bool.eq_iff_iff.mpr (by simpa only [signal,beq_iff_eq] using r)

theorem Test.execute (p : Test) (w : drop x n=p.load s) :
    Counts (passes x 26) (n+172) (p.apply (state x n)).toNat ∧
    drop (passes x 26) (n+172)=s := by
  rw [←p.select w]
  exact restart (n:=n+5) (by rw [Rec.split,w,load,Rec.tail])

def test (positive : Bool) : Test := ⟨positive,!positive,!positive⟩

theorem decision (h : Counts x n k) (positive : Bool) :
    (test positive).apply (state x n)=(if positive then decide (0<k) else decide (k=0)) := by
  obtain ⟨m,u⟩ := h
  cases k with
  | zero =>
    have a : state x n=(mark m).headD cold := by
      rw [At,Twin.train,msize] at u
      rw [←u]
      rfl
    rw [a]; clear a u; revert m; cases positive <;> decide +kernel
  | succ k =>
    obtain ⟨p,_⟩ := At.take (a:=clock) (b:=train clock (mark m) k) u
    have a : state x n=cold := List.cons.inj p |>.1
    rw [a];cases positive <;> simp [test,Test.apply]

end Restart

end Rule30.Grid.Revisit.Pulse23
