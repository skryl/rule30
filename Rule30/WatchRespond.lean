import Rule30.WatchSelector

/-!
The same rule counts down, checks the independent left budget,
computes a selected gate on the two binary digits, and runs the
following accumulator program with no restart.
-/
namespace Rule30.Watched.Control.Twelve.Quarter

open Store
open Gates (Op result)

def program (g : Op) (r : Nat) (cs : List Nat) :=
  plan (commands (10*r))++(send g++plan cs)

def start (g : Op) (d r x : Nat) (cs : List Nat) :=
  launchBits (program g r cs) (pack d x)

variable {x d r : Nat} {u v : Bool}

theorem paired (odd : x.testBit 0=true) (g : Op) (n d r : Nat) (cs : List Nat) :
    Gap (start g (d+n) (n+r) x cs) (30*n) (start g d r (after x n) cs) := by
  obtain ⟨e,f⟩ := drain odd n d
  rw [←permitted] at e
  have k := execute e (program g r cs)
  rw [time,show 3*(10*n)=30*n by omega] at k
  have a : commands (10*(n+r))=commands (10*n)++commands (10*r) := by
    rw [Nat.mul_add]
    generalize 10*n=m
    induction m with
    | zero => rw [Nat.zero_add];rfl
    | succ m ih =>
      rw [Nat.succ_add,commands,List.replicate_succ,commands,List.replicate_succ,List.cons_append]
      exact congrArg (List.cons 2) ih
  rw [start,start,←f,program,a,plan,List.flatMap_append,List.append_assoc]
  exact k

theorem short (odd : x.testBit 0=true) (lt : d<r) (g : Op) (cs : List Nat) :
    First (start g d r x cs) (30*d) := by
  have t := paired odd g d 0 (r-d) cs
  rw [Nat.zero_add,Nat.add_sub_of_le (Nat.le_of_lt lt)] at t
  apply t.report
  rw [alarm_iff,start,launchBits,Control.center,Control.edge]
  refine ⟨?_,active odd _⟩
  rw [program,commands,show 10*(r-d)=10*(r-d)-1+1 by omega,List.replicate_succ]
  rfl

theorem long (odd : x.testBit 0=true) (lt : r<d) (g : Op) (cs : List Nat) :
    First (start g d r x cs) (30*r+1) := by
  have t := paired odd g r (d-r) 0 cs
  rw [Nat.sub_add_cancel (Nat.le_of_lt lt),Nat.add_zero] at t
  apply t.completes
  rw [start,show d-r=d-r-1+1 by omega,pack]
  exact excess _ _ _

theorem arrive (odd : x.testBit 0=true) (e : Word (after x d) u v) (g : Op) (cs : List Nat) :
    let w := output g (after x d)
    Held w (result g u v) ∧ Gap (start g d d x cs) (30*d+64) (input cs w) := by
  have t := paired odd g d 0 0 cs
  rw [Nat.zero_add,Nat.add_zero] at t
  obtain ⟨a,b⟩ := e.decode g cs
  exact ⟨a,t.trans b⟩

theorem sites (g : Op) (d r x i : Nat) (cs : List Nat) :
    start g d r x cs (1+↑(12*d+i))=x.testBit i := by
  rw [start,launchBits,Control.right,←Nat.testBit_shiftRight,extract]

theorem digits (h : Word x u v) (g : Op) (n k : Nat) (cs : List Nat) :
    let s := start g (k+n) (k+n) x cs
    let z := run s (30*n)
    z (port k)=first u n ∧ z (carry k)=second u v n := by
  have f := paired h.tag.odd g n k k cs
  rw [Nat.add_comm n k] at f
  dsimp only
  rw [f.eq,show port k=1+↑(12*k+3) by unfold port;omega,
    show carry k=1+↑(12*k+28) by unfold carry;omega,sites,sites]
  exact (h.advance n).value

theorem use (h : Word x u v) (g : Op) (d : Nat) (c : Bool) (cs : List Nat) :
    let s := start g d d x (packet (.nand c)++cs)
    let y := run s (30*d)
    let t := 30*d+64
    run s t 2=result g (y 4) (y 29) ∧ run s t (-5)=c ∧
    run s (t+100) 2=(!(run s t 2 && run s t (-5))) ∧
    Gap s (t+100) (input cs (update (.nand c) (output g (after x d)))) := by
  obtain ⟨j,k⟩ := arrive h.tag.odd (h.advance d) g (packet (.nand c)++cs)
  obtain ⟨p,q⟩ := apply_instruction (.nand c) cs j rfl
  have w := digits h g d 0 (packet (.nand c)++cs)
  rw [Nat.zero_add] at w
  change run (start _ _ _ _ _) _ 4=_ ∧ run (start _ _ _ _ _) _ 29=_ at w
  dsimp only
  rw [w.1,w.2,(k.trans q).eq,k.eq,data,stored _ j,stored _ p]
  exact ⟨rfl,rfl,rfl,k.trans q⟩

def full (g : Op) (d r x : Nat) (ops : List Instruction) := start g d r x (train ops probe)

theorem schedule (h : Word x u v) (g : Op) (d r : Nat) (ops : List Instruction) :
    let s := full g d r x ops
    if d<r then First s (30*d)
    else if r<d then First s (30*r+1)
    else match verdict ops (result g (first u d) (second u v d)) with
      | none => ¬alarm.eventually s
      | some i => First s (30*d+64+(100*i+1)) := by
  dsimp only
  split
  · exact short h.tag.odd ‹_› _ _
  split
  · exact long h.tag.odd ‹_› _ _
  have l : d=r := by omega
  subst r
  obtain ⟨a,b⟩ := arrive h.tag.odd (h.advance d) g (train ops probe)
  have e := exact_time ops a
  cases k : verdict ops (result g (first u d) (second u v d)) <;> rw [k] at e
  · exact mt b.eventual.mp e
  rename_i i
  exact b.completes (n:=100*i+1) e

end Rule30.Watched.Control.Twelve.Quarter
