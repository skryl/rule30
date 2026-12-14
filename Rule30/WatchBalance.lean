import Rule30.WatchUnpack

/-!
A right count and a left count are independent. Every matched unit
uses 30 ticks. Exhaustion on the right reports immediately, exhaustion
on the left one tick later. Equality transfers the live bit.
-/
namespace Rule30.Watched.Control.Twelve

open Store

def program (r : Nat) (cs : List Nat) := plan (commands (10*r))++(send++plan cs)
def start (d r x : Nat) (cs : List Nat) := launchBits (program r cs) (pack d x)

private theorem word_add (r k : Nat) :
    plan (commands (r+k))=plan (commands r)++plan (commands k) := by
  induction r with
  | zero => rw [Nat.zero_add];rfl
  | succ r ih =>
    have f (n : Nat) : plan (commands (n+1))=op 2++plan (commands n) := by
      rw [commands,List.replicate_succ,plan,List.flatMap_cons];rfl
    rw [Nat.succ_add,f,f,ih,List.append_assoc]

variable {x d r : Nat} {q : Bool}

theorem paired (h : x.testBit 0=true) (n d r : Nat) (cs : List Nat) :
    Gap (start (d+n) (n+r) x cs) (30*n) (start d r (after x n) cs) := by
  obtain ⟨u,v⟩ := drain h n d
  rw [←permitted] at u
  have g := execute u (program r cs)
  rw [time,show 3*(10*n)=30*n by omega] at g
  rw [start,start,←v,program,Nat.mul_add,word_add,List.append_assoc]
  exact g

theorem sooner (h : x.testBit 0=true) (lt : d<r) (cs : List Nat) :
    First (start d r x cs) (30*d) := by
  have t := paired h d 0 (r-d) cs
  rw [Nat.zero_add,Nat.add_sub_of_le (Nat.le_of_lt lt)] at t
  apply t.report
  have e : 0<10*(r-d) := by omega
  rw [alarm_iff,start,launchBits,Control.center,Control.edge]
  refine ⟨?_,active h _⟩
  rw [program,commands,show 10*(r-d)=10*(r-d)-1+1 by omega,List.replicate_succ]
  rfl

theorem later (h : x.testBit 0=true) (lt : r<d) (cs : List Nat) :
    First (start d r x cs) (30*r+1) := by
  have t := paired h r (d-r) 0 cs
  rw [Nat.sub_add_cancel (Nat.le_of_lt lt),Nat.add_zero] at t
  apply t.completes
  rw [start,show d-r=d-r-1+1 by omega,pack]
  exact overshoot _ _

theorem equal (e : Tag (after x d) q) (h : x.testBit 0=true) (cs : List Nat) :
    let w := register (after x d)
    Held w q ∧ Gap (start d d x cs) (30*d+30) (input cs w) := by
  have t := paired h d 0 0 cs
  rw [Nat.zero_add,Nat.add_zero] at t
  obtain ⟨u,v⟩ := unpack e cs
  exact ⟨u,t.trans v⟩

theorem transfer (h : Tag x q) (d : Nat) (cs : List Nat) :
    let w := register (after x d)
    Held w (phase q d) ∧ Gap (start d d x cs) (30*d+30) (input cs w) :=
  equal (h.after d) h.odd cs

end Rule30.Watched.Control.Twelve
