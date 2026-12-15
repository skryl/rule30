import Rule30.WatchHeadCanalNeedleClock

/-! On 10 the first phase-one attempt misses. The generated zero
is consumed before the generated one can be marked. A singleton
one instead follows a productive two-command cycle forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
open Flare.Focus.Path (state successor plus)
open Compass.Pulse (Word)

def source (s : Case) := CTS.initial program (tape s)
def current (s : Case) := state program (tape s)
def marked (s : Case) := Halts CTS.next target.marked (source s)
def atAge (s : Case) := Binary.elapsed program (tape s)
def tick (s : Case) (k : Nat) := 2*atAge s k
def later : Case := .pair true false

theorem words :
    (current later 0).tape=[true,false] ∧
    (current later 1).tape=[false,false,true] ∧
    (current later 2).tape=[false,true] ∧
    (current later 3).tape=[true] := ⟨rfl,rfl,rfl,rfl⟩

theorem timing :
    tick later 0=0 ∧ tick later 1=82 ∧ tick later 2=94 ∧ tick later 3=118 :=
  by decide +kernel

theorem cycle (j : Nat) :
    current .one (2*j)=source .one ∧ current .one (2*j+1)=CTS.next (source .one) := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    have u : current .one (2*(j+1))=source .one := by
      rw [Nat.mul_succ,show 2*j+2=2*j+1+1 from rfl,current,successor,←current,ih.2]
      rfl
    exact ⟨u,by rw [current,successor,←current,u]⟩

theorem productive (j : Nat) :
    let x := current .one (2*j)
    let y := current .one (2*j+1)
    x.tape=[true] ∧ program.rules x.phase=[false,true] ∧ y.tape=[false,true] ∧
    y.phase=target.mark ∧ ¬target.marked y := by
  rw [(cycle j).1,(cycle j).2]
  exact ⟨rfl,rfl,rfl,rfl,fun a => Bool.false_ne_true (Option.some.inj a.2)⟩

theorem continued (i : Nat) :
    ¬CTS.halted (current .one i) ∧ ¬target.marked (current .one i) := by
  have d : i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
  rcases d with l|l
  · rw [l,(cycle _).1]
    exact ⟨fun h => List.cons_ne_nil _ _ h,fun a => (by decide : (0:Nat)≠1) (congrArg Fin.val a.1)⟩
  rw [l,(cycle _).2]
  exact ⟨fun h => List.cons_ne_nil _ _ h,fun a => Bool.false_ne_true (Option.some.inj a.2)⟩

variable (s : Case)

theorem initialMiss : ¬target.marked (source s) :=
  fun a => (by decide : (0:Nat)≠1) (congrArg Fin.val a.1)

theorem skips (h : positive s=true) :
    target.marked (current s (command s)) ∧
    ∀i<command s,¬target.marked (current s i) := by
  cases s with
  | empty | zero | one => cases h
  | pair a b =>
    cases a <;> cases b
    · cases h
    · exact ⟨⟨rfl,rfl⟩,fun i l => by rw [show i=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)];exact initialMiss _⟩
    · refine ⟨⟨rfl,rfl⟩,?_⟩
      intro i l
      change i<3 at l
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · exact initialMiss _
      · exact fun u => Bool.false_ne_true (Option.some.inj u.2)
      exact fun u => (by decide : (0:Nat)≠1) (congrArg Fin.val u.1)
    exact ⟨⟨rfl,rfl⟩,fun i l => by rw [show i=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)];exact initialMiss _⟩

theorem active (h : positive s=true) : Flare.Focus.Path.live program (tape s) (command s+1) := by
  intro i l u
  have g := (skips s h).1
  change target.marked (iterateSource CTS.next (source s) (command s)) at g
  rw [show command s=i+(command s-i) by omega,plus] at g
  exact Queue.silent (p:=target) u _ g

theorem never (h : positive s=false) : ¬marked s := by
  rintro ⟨i,a⟩
  cases s with
  | one => exact (continued i).2 a
  | empty => exact Queue.silent (p:=target) (c:=source .empty) rfl i a
  | zero =>
    cases i
    · exact initialMiss _ a
    exact Queue.silent (p:=target) (c:=CTS.next (source .zero)) rfl _ a
  | pair p q =>
    cases p <;> cases q <;> try cases h
    cases i with
    | zero => exact initialMiss _ a
    | succ i =>
      cases i
      · exact Bool.false_ne_true (Option.some.inj a.2)
      exact Queue.silent (p:=target) (c:=CTS.next (CTS.next (source (.pair false false)))) rfl _ a

theorem outcome : marked s ↔ positive s=true := by
  cases h : positive s
  · exact iff_of_false (never s h) (by decide)
  exact iff_of_true ⟨_,(skips s h).1⟩ rfl

theorem rawAt (i : Nat) :
    Binary.Report (sender s) [2,0] 1 i 0 ↔ target.marked (current s i) :=
  (Binary.markedStep (sender s) (p:=target) (loaded s)
    (Binary.start _ (p:=program) (w:=tape s) rfl) i).symm

theorem reported :
    (∃i,Binary.Report (sender s) [2,0] 1 i 0) ↔ positive s=true :=
  (exists_congr (rawAt s)).trans (outcome s)

theorem advancing (i : Nat) (l : Flare.Focus.Path.live program (tape s) (i+1)) :
    let q := sender s
    let x := current s i
    let u := atAge s i
    Binary.State q x u ∧ Binary.parse q 2 (q.row u) i x.tape=true ∧
    ∃t,0<t ∧ (∀d,Binary.Move q [2,0] (q.row u) d ↔ d=t) ∧
      u+t=atAge s (i+1) ∧ Binary.State q (CTS.next x) (u+t) :=
  Binary.move (loaded s) rfl l

theorem trueTime (h : positive s=true) : tick s (command s)=contact s := by
  cases s with
  | empty | zero | one => cases h
  | pair a b => cases a <;> cases b <;> first | decide +kernel | cases h

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Needle
