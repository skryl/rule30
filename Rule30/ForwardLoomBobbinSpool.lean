import Rule30.ForwardLoomBobbinFibreSource

/-! One recurring control word, written as absolute one positions.
Four sweeps entering at phase 4 leave the phases 4,3,4,3 to
the right and place the identical word between two new outputs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Spool
open Action (act below rep)

def core : Tape := [3,3,4,1,3,4,1,3,4,0,2,4,2,4,0,1,3]
def high : Tape := [4,4,4,4]
def pulse : Tape := [4,3,4,3]
def allowed (b : Bool) (r : Digit) := r != 3 && (!b || r != 2)
abbrev safe (b : Bool) (w : Tape) := w.all (allowed b)=true
def fixed (b : Bool) := if b then pulse else high

def grow (b : Bool) (r : Digit) : Tape :=
  if b then [[0,1,0],[0,1],[],[],[0,1,0,4]][r.val]!
  else [[1,4],[1],[1,0],[],[1,1,2]][r.val]!

def west (u : Tape) := u.flatMap (grow false)++[4,2]
def east (v : Tape) := 0::v.flatMap (grow true)
def span (u v : Tape) := u++core++v
def link (n : Nat) := rep high n
def train (n : Nat) := rep pulse n

theorem engine : act core high=pulse ∧ below core high=[4,2]++core++[0] := by
  decide +kernel

theorem letters (b : Bool) (r : Digit) (h : allowed b r=true) :
    act [r] (fixed b)=fixed b ∧ below [r] (fixed b)=grow b r ∧
    safe b (grow b r) := by
  decide +revert +kernel

variable {b : Bool} {u v : Tape}

theorem expanded (h : safe b u) :
    act u (fixed b)=fixed b ∧ below u (fixed b)=u.flatMap (grow b) ∧
    safe b (u.flatMap (grow b)) := by
  induction u with
  | nil => exact ⟨Action.none _,by cases b <;> rfl,rfl⟩
  | cons r w ih =>
    rw [safe,List.all_cons,Bool.and_eq_true] at h
    obtain ⟨a,c,d⟩ := letters b r h.1
    obtain ⟨k,l,m⟩ := ih h.2
    rw [List.flatMap_cons,show r::w=[r]++w by rfl,Action.append,Action.below.product,a,c,k,l]
    exact ⟨rfl,rfl,by rw [safe,List.all_append,d,m];rfl⟩

theorem westSafe (h : safe false u) : safe false (west u) := by
  have a := (expanded h).2.2
  rw [west,safe,List.all_append,a]
  rfl

theorem eastSafe (h : safe true v) : safe true (east v) := by
  have a := (expanded h).2.2
  rw [east,safe,List.all_cons,a]
  rfl

theorem renew (h : safe false u) (l : safe true v) :
    act (span u v) high=pulse ∧ below (span u v) high=span (west u) (east v) := by
  obtain ⟨a,c,_⟩ := expanded h
  obtain ⟨e,f,_⟩ := expanded l
  change act u high=high at a
  change act v pulse=pulse at e
  change below u high=_ at c
  change below v pulse=_ at f
  rw [span,Action.append,Action.append,Action.below.product,Action.below.product,Action.append,
    a,c,engine.1,engine.2,e,f,span,west,east]
  simp only [List.append_assoc,List.singleton_append,and_self]

theorem repeating (h : safe false u) (l : safe true v) (n : Nat) :
    act (span u v) (link n)=train n := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    rw [link,train,rep,rep,Action.extend,(renew h l).1,(renew h l).2]
    exact congrArg (List.append _) (ih (westSafe h) (eastSafe l))

theorem size (n : Nat) : (link n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [link,rep,List.length_append,←link,ih,Nat.mul_succ,Nat.add_comm]
    rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Spool
