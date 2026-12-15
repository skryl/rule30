import Rule30.ForwardLoomDrumHalt

/-! A positive-time correspondence for every source command. These
dates index one autonomous orbit and supply no input to the row.
The ends of frames correspond to physical pulse positions. -/
namespace Rule30.ForwardLoom.Drum.Source
open Weave (time)
open Weave.Block

abbrev Dates := Nat → Nat
def Rising (f : Dates) := f 0=0 ∧ ∀ i, f i<f (i+1)
def partTime (n d : Nat) (f : Dates) : Dates := fun i =>
  if i<n then i else d+f (i-n)

theorem part_add (n d : Nat) (f : Dates) (i : Nat) :
    partTime n d f (n+i)=d+f i := by
  rw [partTime,if_neg (by omega),show n+i-n=i by omega]

theorem part_rising {n d : Nat} {f : Dates}
    (l : 0<n) (h : n≤d) (v : Rising f) : Rising (partTime n d f) := by
  constructor
  · rw [partTime,if_pos l]
  intro i
  unfold partTime
  split
  · split <;> omega
  rename_i u
  rw [if_neg (by omega),show i+1-n=i-n+1 by omega]
  exact Nat.add_lt_add_left (v.2 _) _

def late : Dates := fun i => 1095*(i/20)+i%20

def discharge (b : Bool) := partTime 20 (time [erase] b+1052) late

def passes (b : Bool) : Tape → Dates
  | [] => discharge b
  | c::w => partTime 20 (26721+306*hit b c) (passes b w)

def preface : Nat → Dates → Dates
  | 0, f => f
  | n+1, f => partTime 20 3816 (preface n f)

def stamp (a b : Bool) (w : Tape) : Dates :=
  partTime 20 (latency b)
    (preface w.length (partTime (front a b+20) (time lead b) (passes b w)))

theorem pass_rising (b : Bool) (w : Tape) : Rising (passes b w) := by
  induction w with
  | nil =>
    rw [passes,discharge]
    apply part_rising (by decide) (by omega)
    exact ⟨rfl,fun i => by unfold late;omega⟩
  | cons c w ih => exact part_rising (by decide) (by omega) ih

theorem before_rising {f : Dates} (h : Rising f) (n : Nat) : Rising (preface n f) := by
  induction n with
  | zero => exact h
  | succ n ih => exact part_rising (by decide) (by decide) ih

theorem rising (a b : Bool) (w : Tape) : Rising (stamp a b w) :=
  part_rising (by decide) (by cases b <;> decide) <|
    before_rising (part_rising (by omega) (by cases a <;> cases b <;> decide +kernel)
      (pass_rising b w)) _

theorem earlier (a b : Bool) (w : Tape) {i j : Nat} (v : i<j) :
    stamp a b w i<stamp a b w j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have g := (rising a b w).2 j
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ v) with h|h
    · exact Nat.lt_trans (ih h) g
    rw [h];exact g

theorem preface_add (n : Nat) (f : Dates) (i : Nat) :
    preface n f (20*n+i)=3816*n+f i := by
  induction n with
  | zero => simp [preface]
  | succ n ih =>
    rw [preface,show 20*(n+1)+i=20+(20*n+i) by omega,part_add,ih];omega

def rawTime (b : Bool) (n : Nat) := latency b+3816*n
def tokenTime (b : Bool) (n : Nat) (u : Tape) :=
  rawTime b n+time lead b+time (train u) b

theorem first_stamp (a b : Bool) (w : Tape) :
    stamp a b w (first w)=rawTime b w.length := by
  rw [stamp,first,part_add,←Nat.add_zero (20*w.length),preface_add,
    partTime,if_pos (by omega),Nat.add_zero];rfl

theorem passes_add (b : Bool) (u v : Tape) (i : Nat) :
    passes b (u++v) (20*u.length+i)=time (train u) b+passes b v i := by
  induction u with
  | nil => simp [train,time]
  | cons c u ih =>
    rw [List.cons_append,List.length_cons,passes,show 20*(u.length+1)+i=20+(20*u.length+i)
      by omega,part_add,ih,train,Weave.time_add,(single b c).2.2.1,(single b c).2.2.2];omega

theorem prefix_stamp (a b : Bool) (u v : Tape) (i : Nat) :
    stamp a b (u++v) (start a b (u++v)+20*u.length+i)=
      tokenTime b (u++v).length u+passes b v i := by
  rw [stamp,show start a b (u++v)+20*u.length+i=
    20+(20*(u++v).length+(front a b+20+(20*u.length+i))) by unfold start first;omega,
    part_add,preface_add,part_add,passes_add,tokenTime,rawTime]
  omega

theorem after_stamp (a b : Bool) (w : Tape) (i : Nat) :
    stamp a b w (total a b w+i)=tokenTime b w.length w+discharge b i := by
  have z := prefix_stamp a b w [] i
  rw [List.append_nil,passes] at z
  exact z

theorem stage_eq (b : Bool) (w : Tape) :
    tokenTime b w.length w+time [erase] b=stage b w := by
  have z := (train_eq b w).2.2.2
  have e := (initial b).2.2.2.2.2.2
  unfold tokenTime rawTime stage;omega

theorem due_stamp (a b : Bool) (w : Tape) (k : Nat) :
    stamp a b w (total a b w+20*(k+1))=due b w (k+1) := by
  rw [after_stamp,discharge,show 20*(k+1)=20+20*k by omega,part_add,late,due]
  have := stage_eq b w;omega

theorem last_stamp (a b : Bool) (w : Tape) :
    stamp a b w (index a b w)=cut b w := by
  have z := due_stamp a b w (loads b w-1)
  have l : 0<loads b w := by unfold loads;omega
  have e := (geometry b w).2.2.2.1
  rw [Nat.sub_add_cancel l,due] at z
  rw [index,z];omega

end Rule30.ForwardLoom.Drum.Source
