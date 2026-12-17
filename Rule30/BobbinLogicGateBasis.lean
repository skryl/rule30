import Rule30.BobbinLogicGate

/-! Four independently adjustable entries. Each adjustment word fixes
all earlier cursors and increments the last exit at precisely one pair. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gate
open Action (act rep)
set_option Elab.async false

def start : Tape := [2,2,0,3,1,4,4,3,1,4]
def knob : Bool → Bool → Tape
  | false,false => [1,1,4,1,1]
  | false,true  => [4,0,0,0,0,1,1,1,1]
  | true,false  => [0,0,0,2,0,0]
  | true,true   => [0,0,2,0,0,0]

def entry (x y : Bool) (v : Digit) (a b : Bool) : Digit :=
  if x=a ∧ y=b then v else 0

def tune (x y : Bool) (v : Digit) := rep (knob x y) v.val

def program (f : Goal) :=
  start ++ tune false false (f false false) ++ tune false true (f false true) ++
    tune true false (f true false) ++ tune true true (f true true)

theorem start.fixed (a b : Bool) : act start (path a b)=feed a b 0 := by
  decide +revert +kernel

theorem knob.starts (x y a b : Bool) :
    act (knob x y) (feed a b 0)=feed a b (entry x y 1 a b) := by
  decide +revert +kernel

def stem (a b : Bool) : Tape := [1,bit a,3+(bit a+bit b)]

theorem increment (x y a b : Bool) (v : Digit) :
    act (knob x y) (feed a b v)=feed a b (v+entry x y 1 a b) := by
  have e := knob.starts x y a b
  have split (d : Digit) : feed a b d=stem a b++[endAt b d] := rfl
  rw [split,split,last] at e
  have first := List.append_inj_left e (Action.length ..)
  rw [first] at e
  have k := (List.cons.inj (List.append_cancel_left e)).1
  have g (j : Bool) (r d u : Digit) :
      endAt j 0+d=endAt j r → endAt j u+d=endAt j (u+r) := by decide +revert
  rw [split,split,last,first,g _ _ _ v k]

theorem repeatIncrement (x y a b : Bool) (v : Digit) (k : Nat) :
    act (rep (knob x y) k) (feed a b v)=feed a b (v+entry x y (phase k) a b) := by
  induction k with
  | zero =>
    rw [rep,Action.none]
    have d : entry x y (phase 0) a b=0 := by unfold entry;split <;> rfl
    rw [d,(show ∀r : Digit,r+0=r by decide)]
  | succ k ih =>
    rw [Action.rep.back,Action.append,ih,increment,phase.add]
    unfold entry
    split
    · rw [(show ∀r s : Digit,r+s+1=r+(s+1) by decide)]
    rw [(show ∀r : Digit,r+0=r by decide)]

theorem tune.effect (x y a b : Bool) (v z : Digit) :
    act (tune x y z) (feed a b v)=feed a b (v+entry x y z a b) := by
  rw [tune,repeatIncrement,(show ∀r : Digit,phase r.val=r by decide)]

theorem program.correct (f : Goal) : Drives (program f) f := by
  intro a b
  have z (r : Digit) : 0+r=r := by decide +revert
  have t (r : Digit) : r+0=r := by decide +revert
  simp only [program,Action.append,start.fixed,tune.effect]
  cases a <;> cases b <;> simp [entry,z,t]

theorem tune.length (x y : Bool) (v : Digit) :
    (tune x y v).length=(knob x y).length*v.val := by decide +revert +kernel

theorem program.length (f : Goal) : (program f).length≤114 := by
  simp only [program,List.length_append,tune.length]
  change 10+5*(f false false).val+9*(f false true).val+
    6*(f true false).val+6*(f true true).val≤114
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Gate
