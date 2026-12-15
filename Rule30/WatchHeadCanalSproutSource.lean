import Rule30.WatchHeadCanalWireResult

/-! Two generated positive times, two exhausted tapes, and two
unbounded silent computations. The supported tape suffixes are
00, 01, and 10. All three original letters have independent pins. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
open Compass.Pulse (Word)

def block : Word := [false,true,false,true]
def expansion := block ++ block
def prog : CTS.Program := ⟨4,by decide,fun i => match i.val with
  | 1 => [true]
  | 2 => expansion
  | _ => []⟩
def goal : Plan.Target := ⟨prog,⟨3,by decide⟩,8,by decide,by decide⟩

def source (a b c : Bool) := CTS.initial prog [a,b,c]
def current (a b c : Bool) (k : Nat) := iterateSource CTS.next (source a b c) k
def marked (a b c : Bool) := Halts CTS.next goal.marked (source a b c)
def Valid (b c : Bool) := b=false ∨ c=false

def copies : Nat → Word
  | 0 => []
  | k+1 => block ++ copies k

def growing (n : Nat) : CTS.Config prog := ⟨⟨3,by decide⟩,copies (n+2)⟩
def stage (n : Nat) := 3+4*n

private theorem extend (n : Nat) : copies n ++ block=copies (n+1) := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    change (block++copies n)++block=block++copies (n+1)
    rw [List.append_assoc,ih]

private theorem growth (n : Nat) :
    iterateSource CTS.next (growing n) 4=growing (n+1) := by
  let v := copies (n+1)
  have h : iterateSource CTS.next (growing n) 4=
      (⟨⟨3,by decide⟩,v++expansion⟩ : CTS.Config prog) := by
    change iterateSource CTS.next (⟨⟨3,by decide⟩,block++v⟩ : CTS.Config prog) 4=_
    simp [iterateSource,CTS.next,block,prog,List.append_assoc]
  rw [h,expansion,←List.append_assoc,show v=copies (n+1) from rfl,extend,extend]
  rfl

def view (s : CTS.Config prog) :=
  s.tape.head?.isSome && !(s.phase.val == 3 && s.tape.head? == some true)

private theorem decode {s : CTS.Config prog} (h : view s=true) :
    ¬CTS.halted s ∧ ¬goal.marked s := by
  constructor
  · intro p
    rw [view,show s.tape=[] from p] at h
    contradiction
  rintro ⟨p,q⟩
  have v : s.phase.val=3 := congrArg Fin.val p
  rw [view,v,q] at h
  contradiction

variable (a b c : Bool)

theorem repeated (n : Nat) : current a false true (stage n)=growing n := by
  induction n with
  | zero => cases a <;> rfl
  | succ n ih =>
    rw [show stage (n+1)=stage n+4 by unfold stage;omega,current,Latch.Scan.add prog,
      ←current,ih,growth]

theorem expands (n : Nat) :
    (current a false true (stage n)).tape.length=8+4*n := by
  have h (k : Nat) : (copies k).length=4*k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [copies,List.length_append,ih,show block.length=4 by decide];omega
  rw [repeated]
  change (copies (n+2)).length=_
  rw [h];omega

theorem prior (i : Nat) (l : i<3) :
    ¬CTS.halted (current a b c i) ∧ ¬goal.marked (current a b c i) :=
  decode ((by decide +kernel : ∀ a b c, ∀ j : Fin 3, view (current a b c j.val)=true)
    a b c ⟨i,l⟩)

theorem grows (k : Nat) :
    ¬CTS.halted (current a false true k) ∧ ¬goal.marked (current a false true k) := by
  by_cases e : k<3
  · exact prior _ _ _ _ e
  let n := (k-3)/4
  let u := k-stage n
  have h : k=stage n+u ∧ u<4 := by unfold u stage n;omega
  rw [h.1,current,Latch.Scan.add prog,←current,repeated]
  apply decode
  rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 by omega) with g|g|g|g <;> rw [g] <;> simp [view,iterateSource,CTS.next,growing,copies,block,prog] <;> decide

theorem generation :
    (current a true false 1).tape=[true,false] ∧
    (current a true false 2).tape=[false,true] ∧
    (current a true false 3).tape=[true] ∧
    goal.marked (current a true false 3) ∧ CTS.halted (current a true false 4) := by
  cases a <;> exact ⟨rfl,rfl,rfl,⟨rfl,rfl⟩,rfl⟩

theorem ending : CTS.halted (current a false false 3) := by cases a <;> rfl

theorem event (h : Valid b c) (k : Nat) :
    goal.marked (current a b c k) ↔ b=true ∧ k=3 := by
  constructor
  · intro g
    have l : 3≤k := by
      apply Nat.le_of_not_gt
      exact fun d => (prior _ _ _ _ d).2 g
    cases b
    · cases c
      · rw [show k=3+(k-3) by omega,current,Latch.Scan.add] at g
        exact False.elim (Queue.silent (p:=goal) (c:=current a false false 3) (ending a) _ g)
      exact False.elim ((grows a k).2 g)
    have q : c=false := h.resolve_left (by decide)
    subst c
    by_cases e : k=3
    · exact ⟨rfl,e⟩
    rw [show k=4+(k-4) by omega,current,Latch.Scan.add] at g
    exact False.elim (Queue.silent (p:=goal) (c:=current a true false 4)
      (generation a).2.2.2.2 _ g)
  rintro ⟨rfl,rfl⟩
  have e : c=false := h.resolve_left (by decide)
  rw [e]
  exact (generation a).2.2.2.1

theorem qualifies (h : Valid b c) : marked a b c ↔ b=true := by
  constructor
  · rintro ⟨k,g⟩
    exact ((event _ _ _ h k).mp g).1
  exact fun f => ⟨3,(event _ _ _ h _).mpr ⟨f,rfl⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sprout
