import Rule30.WatchHeadCanalLaneResult

/-! A seven-appendant source. On 10 the marked event reads a
second-generation child. On 01 and 11 the tape grows without
bound and phase three keeps reading zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
open Compass.Pulse (Word)

def expansion : Word :=
  [false,false,true,true,false,true,true,false,false,false,true,false,true]

def program : CTS.Program := ⟨7,by decide,fun i => match i.val with
  | 0 | 2 => [true]
  | 1 => expansion
  | _ => []⟩

def goal : Plan.Target := ⟨program,⟨3,by decide⟩,13,by decide,by decide⟩

def source (a b : Bool) := CTS.initial program [a,b]
def current (a b : Bool) (k : Nat) := iterateSource CTS.next (source a b) k
def marked (a b : Bool) := Halts CTS.next goal.marked (source a b)

def group (a odd : Bool) : Word :=
  if a then [false,true,true,false,false,odd,true]
  else [true,true,false,false,odd,true,false]

def tail (a : Bool) : Word := if a then [false,true,true] else [true]
def start (a : Bool) := group a false ++ tail a
def more (a : Bool) := if a then expansion ++ [true] else [true] ++ expansion
def copies (a : Bool) : Nat → Word
  | 0 => []
  | k+1 => more a ++ copies a k

def view (s : CTS.Config program) :=
  s.tape.head?.isSome && !(s.phase.val == 3 && s.tape.head? == some true)

private theorem decode {s : CTS.Config program} (h : view s=true) :
    ¬CTS.halted s ∧ ¬goal.marked s := by
  constructor
  · intro p
    rw [view,show s.tape=[] from p] at h
    contradiction
  rintro ⟨p,q⟩
  have v : s.phase.val=3 := congrArg Fin.val p
  rw [view,v,q] at h
  contradiction

private theorem push (a odd : Bool) (w : Word) :
    iterateSource CTS.next (CTS.initial program (group a odd ++ w)) 7=
      CTS.initial program (w++more a) := by
  cases a <;> cases odd <;>
    simp [iterateSource,CTS.next,CTS.initial,group,program,more,List.append_assoc] <;> decide

private theorem turn (a odd : Bool) (w : Word) (i : Nat) (l : i<7) :
    view (iterateSource CTS.next (CTS.initial program (group a odd ++ w)) i)=true := by
  have e : view (iterateSource CTS.next (CTS.initial program (group a odd ++ w)) i)=
      view (iterateSource CTS.next (CTS.initial program (group a odd)) i) := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases a <;> cases odd <;> rfl
  rw [e]
  exact (by decide +kernel : ∀ a odd, ∀ j : Fin 7,
    view (iterateSource CTS.next (CTS.initial program (group a odd)) j.val)=true) a odd ⟨i,l⟩

private theorem append (a : Bool) (n : Nat) :
    copies a n ++ more a=copies a (n+1) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change (more a ++ copies a n) ++ more a=more a++copies a (n+1)
    rw [List.append_assoc,ih]

def span (n : Nat) := 7+14*n
def active (a : Bool) (n : Nat) := start a ++ copies a n

private theorem split (a : Bool) (n : Nat) :
    iterateSource CTS.next (CTS.initial program (active a n)) 7=
      CTS.initial program (group a true ++ active a n) := by
  rw [active,start,List.append_assoc,push,List.append_assoc,append,copies,
    ←List.append_assoc,show tail a++more a=group a true++(group a false++tail a)
      by cases a <;> decide +kernel]
  simp only [List.append_assoc]

private theorem extend (a : Bool) (n : Nat) :
    iterateSource CTS.next (CTS.initial program (group a true ++ active a n)) 7=
      CTS.initial program (active a (n+1)) := by
  rw [push,active,List.append_assoc,append];rfl

theorem repeated (a : Bool) (n : Nat) :
    current a true (span n)=CTS.initial program (active a n) ∧
    current a true (span n+7)=CTS.initial program (group a true ++ active a n) := by
  have e : current a true (span n)=CTS.initial program (active a n) := by
    induction n with
    | zero => cases a <;> rfl
    | succ n ih =>
      rw [show span (n+1)=span n+7+7 by unfold span;omega,current,
        Latch.Scan.add program,Latch.Scan.add program,←current,ih,split,extend]
  exact ⟨e,by rw [current,Latch.Scan.add program,←current,e,split]⟩

theorem expands (a : Bool) (n : Nat) :
    (current a true (span n)).tape.length=(if a then 10 else 8)+14*n := by
  have h : (copies a n).length=14*n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [copies,List.length_append,ih,show (more a).length=14 by cases a <;> decide]
      omega
  rw [(repeated a n).1]
  change (start a ++ copies a n).length=_
  rw [List.length_append,h]
  cases a <;> rfl

theorem grows (a : Bool) (k : Nat) :
    ¬CTS.halted (current a true k) ∧ ¬goal.marked (current a true k) := by
  apply decode
  by_cases h : k<7
  · exact (by decide +kernel : ∀ a, ∀ i : Fin 7, view (current a true i.val)=true) a ⟨k,h⟩
  let n := (k-7)/14
  by_cases l : k<span n+7
  · rw [show k=span n+(k-span n) by unfold span n at l ⊢;omega,current,Latch.Scan.add program,
      ←current,(repeated a n).1,active,start,List.append_assoc]
    exact turn _ _ _ _ (by unfold span n at l ⊢;omega)
  rw [show k=span n+7+(k-(span n+7)) by omega,current,Latch.Scan.add program,
    ←current,(repeated a n).2]
  exact turn _ _ _ _ (by unfold span n at l ⊢;omega)

theorem generation :
    (current true false 1).tape=[false,true] ∧
    (current true false 2).tape=[true] ∧
    (current true false 3).tape=[true] ∧
    (∀ i<3, ¬goal.marked (current true false i)) ∧
    goal.marked (current true false 3) ∧ CTS.halted (current true false 4) := by
  refine ⟨rfl,rfl,rfl,?_,⟨rfl,rfl⟩,rfl⟩
  intro i h
  have p : ∀ j : Fin 3, view (current true false j.val)=true := by decide +kernel
  exact (decode (p ⟨i,h⟩)).2

theorem event (a b : Bool) : marked a b ↔ a=true ∧ b=false := by
  constructor
  · rintro ⟨k,p⟩
    cases b
    · cases a
      · exfalso
        match k with
        | 0 => exact Bool.false_ne_true (Option.some.inj p.2)
        | 1 => exact Bool.false_ne_true (Option.some.inj p.2)
        | k+2 =>
          rw [show k+2=2+k by omega,Latch.Scan.add] at p
          exact Queue.silent (p:=goal) (c:=current false false 2) rfl k p
      exact ⟨rfl,rfl⟩
    exact False.elim ((grows a k).2 p)
  rintro ⟨rfl,rfl⟩
  exact ⟨3,generation.2.2.2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
