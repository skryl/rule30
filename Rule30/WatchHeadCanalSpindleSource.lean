import Rule30.WatchHeadCanalSpindleClock

/-! Tapes 100 and 101 first append at time zero and miss at
65. At 71 the first tape deletes and the second writes again.
At different dates they reach the same first generated one. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
open Flare.Focus.Path (state successor plus)
open Compass.Pulse (Word)

def source (s : Case) := CTS.initial program (tape s)
def current (s : Case) := state program (tape s)
def marked (s : Case) := Halts CTS.next target.marked (source s)
def atAge (s : Case) := Binary.elapsed program (tape s)
def tick (s : Case) (k : Nat) := atAge s k

theorem words (c : Bool) :
    (current (mixed c) 0).tape=[true,false,c] ∧
    (current (mixed c) 1).tape=[false,c,true,false] ∧
    (current (mixed c) 2).tape=[c,true,false] ∧
    (current (mixed c) 3).tape=[true,false]++(if c then [true,false] else []) := by
  cases c <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem timing (c : Bool) :
    tick (mixed c) 0=0 ∧ tick (mixed c) 1=65 ∧ tick (mixed c) 2=71 ∧
    tick (mixed c) 3=(if c then 331 else 83) := by cases c <;> decide +kernel

theorem cycle (j : Nat) :
    current loop (2*j)=source loop ∧ current loop (2*j+1)=CTS.next (source loop) := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    have u : current loop (2*(j+1))=source loop := by
      rw [Nat.mul_succ,show 2*j+2=2*j+1+1 from rfl,current,successor,←current,ih.2]
      rfl
    exact ⟨u,by rw [current,successor,←current,u]⟩

theorem productive (j : Nat) :
    let x := current loop (2*j)
    let y := current loop (2*j+1)
    x.tape=[true,false] ∧ program.rules x.phase=[true,false] ∧ y.tape=[false,true,false] ∧
    y.phase=target.mark ∧ ¬target.marked y := by
  rw [(cycle j).1,(cycle j).2]
  exact ⟨rfl,rfl,rfl,rfl,fun a => Bool.false_ne_true (Option.some.inj a.2)⟩

theorem continued (i : Nat) :
    ¬CTS.halted (current loop i) ∧ ¬target.marked (current loop i) := by
  have d : i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
  rcases d with l|l
  · rw [l,(cycle _).1]
    exact ⟨fun h => List.cons_ne_nil _ _ h,fun a => (by decide : (0:Nat)≠1) (congrArg Fin.val a.1)⟩
  rw [l,(cycle _).2]
  exact ⟨fun h => List.cons_ne_nil _ _ h,fun a => Bool.false_ne_true (Option.some.inj a.2)⟩

variable (s : Case)

private theorem finite :
    command s≤3 ∧
    (positive s=true → target.marked (current s (command s)) ∧
      tick s (command s)=contact s ∧
      ∀ i : Fin 3,i.val<command s → ¬target.marked (current s i.val)) ∧
    (positive s=false → s≠loop → CTS.halted (current s 3) ∧
      ∀ i : Fin 3,¬target.marked (current s i.val)) := by
  unfold Plan.Target.marked CTS.halted
  cases s with
  | empty => decide +kernel
  | one a => cases a <;> decide +kernel
  | pair a b => cases a <;> cases b <;> decide +kernel
  | triple a b c => cases a <;> cases b <;> cases c <;> decide +kernel

theorem trueTime (h : positive s=true) : tick s (command s)=contact s :=
  ((finite s).2.1 h).2.1

theorem skips (h : positive s=true) :
    target.marked (current s (command s)) ∧
    ∀i<command s,¬target.marked (current s i) :=
  ⟨((finite s).2.1 h).1,fun i l =>
    ((finite s).2.1 h).2.2 ⟨i,Nat.lt_of_lt_of_le l (finite s).1⟩ l⟩

theorem active (h : positive s=true) : Flare.Focus.Path.live program (tape s) (command s+1) := by
  intro i l u
  have g := (skips s h).1
  change target.marked (iterateSource CTS.next (source s) (command s)) at g
  rw [show command s=i+(command s-i) by omega,plus] at g
  exact Queue.silent (p:=target) u _ g

theorem never (h : positive s=false) : ¬marked s := by
  rintro ⟨i,a⟩
  by_cases v : s=loop
  · subst s
    exact (continued i).2 a
  obtain ⟨u,w⟩ := (finite s).2.2 h v
  by_cases r : i<3
  · exact w ⟨i,r⟩ a
  rw [show i=3+(i-3) by omega,plus] at a
  exact Queue.silent (p:=target) u _ a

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

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Spindle
