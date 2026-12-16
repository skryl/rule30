import Rule30.TagRelayApexSelvedgeLatch

/-!
Arbitrary experimental substitutions at the same physical contact.
An identity substitution leaves every site unchanged. Each read
before the next substitution is a fresh value on site 217.
-/
namespace Rule30.TagRelay.Apex.Selvedge.Latch
open HiddenTile.Holly.Home.Sixteen (Ready)
set_option Elab.async false

abbrev Change := Bool → Bool
abbrev Changes := List Change

def holds : Nat → List Command
  | 0 => []
  | n+1 => command 15::holds n

def elapsed (n : Nat) := 17982*n

def amend (x : Row) (f : Change) := put x (f (contact x))
def round (x : Row) (f : Change) := run (amend x f) 496

def result : Changes → Bool → Bool
  | [],s => s
  | f::fs,s => result fs (f s)

def advance (x : Row) (fs : Changes) := fs.foldl round x

def trace (x : Row) : Changes → Nat → Row
  | [],t => run x t
  | f::fs,t => if t<17486 then run x t else if t<17982 then run (amend x f) (t-17486)
    else trace (round x f) fs (t-17982)

theorem size (n : Nat) : Sequence.size (holds n)=elapsed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [holds,Sequence.size,ih,show (command 15).cost=17982 by rfl]
    unfold elapsed
    omega

theorem retains (n : Nat) (s : Bool) : Sequence.eval (holds n) (slot s)=slot s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [holds,Sequence.eval,phase,ih]

theorem append (m n : Nat) : holds (m+n)=holds m++holds n := by
  induction m with
  | zero => simp [holds]
  | succ m ih => rw [Nat.succ_add,holds,holds,ih,List.cons_append]

theorem next (x : Row) (f : Change) (fs : Changes) (t : Nat) :
    trace x (f::fs) (17982+t)=trace (round x f) fs t := by
  rw [trace,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem later (x : Row) (fs gs : Changes) (t : Nat) :
    trace x (fs++gs) (elapsed fs.length+t)=trace (advance x fs) gs t := by
  induction fs generalizing x with
  | nil => simp [advance,elapsed]
  | cons f fs ih =>
    rw [List.cons_append,List.length_cons,
      show elapsed (fs.length+1)+t=17982+(elapsed fs.length+t) by unfold elapsed;omega,next,ih]
    simp only [advance,List.foldl_cons]

theorem suffix (x : Row) (fs : Changes) (t : Nat) :
    trace x fs (elapsed fs.length+t)=run (advance x fs) t := by
  simpa only [List.append_nil,trace] using later x fs [] t

theorem ordinary (x : Row) (n t : Nat) :
    trace x (List.replicate n id) t=run x t := by
  induction n generalizing x t with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,trace]
    split
    · rfl
    split
    · rw [amend,id,untouched,←run_add,Nat.add_sub_of_le (by omega)]
    · rw [ih,round,amend,id,untouched,←run_add,←run_add,show 17486+(496+(t-17982))=t by omega]

variable {x y z : Row} {s b : Bool} {fs : Changes}

theorem rolled (g : Ready x (issue 15 y) (slot s)) (f : Change) :
    Ready (round x f) y (slot (f s)) := by
  have e := stored g (f (contact x))
  rw [measured g] at e
  unfold round amend
  rw [measured g]
  exact e

theorem runAll (g : Ready x (Sequence.lay (holds fs.length) y) (slot s)) :
    Ready (advance x fs) y (slot (result fs s)) := by
  induction fs generalizing x s with
  | nil => exact g
  | cons f fs ih =>
    rw [List.length_cons,holds,Sequence.lay] at g
    rw [result]
    simpa only [advance,List.foldl_cons] using ih (rolled (y:=Sequence.lay (holds fs.length) y) g f)

theorem reread (g : Ready x (Sequence.lay (holds (fs.length+1)) y) (slot s)) :
    contact (advance x fs)=result fs s := by
  rw [append,Sequence.lay_append] at g
  exact measured (y:=y) (runAll (fs:=fs) g)

theorem change (g : Ready x (Sequence.lay (holds (fs.length+1)) y) (slot s))
    (f : Change) (gs : Changes) (j : Int) :
    trace x (fs++f::gs) (elapsed fs.length+17486) j≠run (advance x fs) 17486 j ↔
      j=217 ∧ f (result fs s)≠result fs s := by
  rw [later,trace,if_neg (by decide),if_pos (by decide),Nat.sub_self,run,amend,only,reread g]

private theorem sameRound (g : Ready x (issue 15 y) (slot s))
    (h : Ready z (issue 15 y) (slot b)) (t : Nat) (l : t≤17982) :
    run x t sensor=run z t sensor := by
  have a := Echo.basic 15
  by_cases d : t=2115
  · subst t
    rw [a.2.1 (y:=y) g,a.2.1 (y:=y) h]
    cases s <;> cases b <;> decide
  exact a.2.2 (y:=y) g h l d

theorem blind (g : Ready x (Sequence.lay (holds fs.length) y) (slot s))
    (h : Ready z (Sequence.lay (holds fs.length) y) (slot b))
    (t : Nat) (l : t<elapsed fs.length) : trace x fs t sensor=run z t sensor := by
  induction fs generalizing x z s t with
  | nil => simp [elapsed] at l
  | cons f fs ih =>
    rw [List.length_cons,holds,Sequence.lay] at g h
    by_cases d : t<17982
    · have a := sameRound (y:=Sequence.lay (holds fs.length) y) g h t (by omega)
      rw [trace]
      split
      · exact a
      rw [amend,quiet _ _ _ (by omega),Nat.add_sub_of_le (by omega),a]
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt d)
    have q := (command 15).send h
    rw [phase] at q
    rw [next,run_add]
    exact ih (rolled (y:=Sequence.lay (holds fs.length) y) g f) q u
      (by rw [List.length_cons] at l;unfold elapsed at *;omega)

end Rule30.TagRelay.Apex.Selvedge.Latch
