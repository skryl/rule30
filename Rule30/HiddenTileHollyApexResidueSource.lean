import Rule30.ForwardLoomBobbinCompare

/-! Two variable-length binary words, separated by one marker.
Each source symbol has a fixed X/Y substitution. Every input ends
in four X records and one literal zero. -/
namespace Rule30.TagRelay.Apex.Bank.Residue
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo
open ForwardLoom.Bobbin.Fifo.Depth (Open survives drop)
set_option maxRecDepth 7000
set_option maxHeartbeats 10000000

def block (b : Bool) : Word :=
  if b then [false,true,false,false,false,false] else [false,false,false,false,false]
def letters (w : Word) := w.flatMap block
def marker : Word := [false,false,false,true,false,false]
def sourceInput (u v : Word) :=
  load (letters u++marker++letters v++[false,false,false,false])
def exhausts (u v : Word) := ∃t,line source (sourceInput u v) t=[]

def ink : Word → Tape
  | [] => []
  | false::w => ink w
  | true::w => 3::ink w
def read (q : Digit) : Word → Digit
  | [] => q
  | false::w => read q w
  | true::w => read (q+1) w
def weight := read 0

theorem offset (q : Digit) (w : Word) : read q w=q+weight w := by
  induction w generalizing q with
  | nil => decide +revert +kernel
  | cons b w ih =>
    cases b
    · exact ih _
    change read (q+1) w=q+read 1 w
    rw [ih,ih 1]
    exact (by decide +kernel : ∀x y : Digit,x+1+y=x+(1+y)) q _

theorem encoded (w z : Word) :
    count 1 (letters w++z)=pre (ink w) (count 1 z) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [letters,List.flatMap_cons,←letters,List.append_assoc,count.append]
    have h : (count 1 (block b)).write=1 := by cases b <;> rfl
    rw [h,ih]
    cases b <;> rfl

theorem two (u v : Word) :
    turns (scan 0 (sourceInput u v)) 2=⟨0,ink u++0::ink v⟩ := by
  rw [sourceInput,transduction,List.append_assoc,List.append_assoc,
    encoded,count.append  marker,show (count 1 marker).write=1 by rfl,encoded]
  change State.mk 0 (ink u++0::(ink v++[]))=_
  rw [List.append_nil]

theorem emit (q : Digit) (w : Word) (z : Tape) : send q (ink w++z)=send (read q w) z := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact ih _
    rw [ink,List.cons_append,send.cons]
    exact ih _

def single (a b : Digit) : State := ⟨a+b,[a]⟩

theorem reduced (u v : Word) :
    turns (scan 0 (sourceInput u v)) 3=single (weight u) (weight v) := by
  rw [show 3=2+1 from rfl,turns,two,turn,emit]
  change send (weight u) (0::ink v)=_
  rw [send.cons,←List.append_nil (ink v),emit,send.nil,offset]
  rfl

def accepts (a b : Digit) :=
  [[false,true,true,true,false],[true,false,true,false,false],
   [true,false,false,false,false],[true,true,true,true,true],
   [false,true,false,false,false]][a.val]![b.val]!
def horizon (a b : Digit) :=
  [[0,3,3,2,0],[2,11,3,0,0],[2,4,0,0,0],[1,1,1,1,1],[0,4,11,10,3]][a.val]![b.val]!
def endState (a b : Digit) := turns (single a b) (horizon a b)

private theorem certified (a b : Digit) :
    let s := endState a b
    if accepts a b then s.ones=[] else s.ones≠[] ∧
      (s.write=4 ∧ s.ones.contains 3=false ∨ turns s 2=s ∧ (turns s 1).ones≠[]) := by
  decide +revert +kernel

private theorem cycle (s : State) (e : turns s 2=s)
    (a : s.ones≠[]) (b : (turns s 1).ones≠[]) (m : Nat) :
    (turns s m).ones≠[] ∧ (turns s (m+1)).ones≠[] := by
  induction m with
  | zero => exact ⟨a,b⟩
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    rw [show m+1+1=2+m by omega,turns.add,e]
    exact ih.1

theorem cases25 (a b : Digit) : drains (single a b) ↔ accepts a b=true := by
  rw [drop _ (horizon a b)]
  have h := certified a b
  dsimp only at h
  by_cases u : accepts a b=true
  · rw [if_pos u] at h
    exact iff_of_true ⟨0,h⟩ u
  rw [if_neg u] at h
  refine iff_of_false ?_ u
  rintro ⟨m,r⟩
  let s := endState a b
  change (turns s m).ones=[] at r
  rcases h.2 with l|l
  · have d : Open s.ones := by
      refine ⟨h.1,?_⟩
      intro i g p
      subst i
      have c : s.ones.contains 3=true := by simpa using g
      exact Bool.noConfusion (l.2.symm.trans c)
    rw [show s=⟨4,s.ones⟩ from congrArg (fun q => State.mk q s.ones) l.1] at r
    exact survives _ d _ r
  exact (cycle _ l.1 h.1 l.2 m).1 r

theorem sourceResult (u v : Word) :
    exhausts u v ↔ accepts (weight u) (weight v)=true := by
  rw [exhausts,halt,drop _ 3,reduced,cases25]

end Rule30.TagRelay.Apex.Bank.Residue
