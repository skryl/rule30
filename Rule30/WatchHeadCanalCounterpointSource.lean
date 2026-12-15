import Rule30.WatchHeadCanalCounterpointClock

/-! The late branch writes twice before its first mark. The
negative 11 has two real appends and a failed marked slot each
lap, for arbitrarily many laps. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
open Flare.Focus.Path (state successor plus)
open Flare.Focus (cfg)
open Compass.Pulse (Word)

def current (a b : Bool) := state program [a,b]
def marked (a b : Bool) := Halts CTS.next target.marked (CTS.initial program [a,b])
def time (a b : Bool) (k : Nat) := 2*Binary.elapsed program [a,b] k
def command (a : Bool) := if a then 5 else 2

theorem shortTapes :
    (current false true 0).tape=[false,true] ∧
    (current false true 1).tape=[true] ∧
    (current false true 2).tape=[true] ∧
    (current false true 3).tape=[] := ⟨rfl,rfl,rfl,rfl⟩

theorem longTapes :
    (current true false 0).tape=[true,false] ∧
    (current true false 1).tape=[false,false,true] ∧
    (current true false 2).tape=[false,true] ∧
    (current true false 3).tape=[true] ∧
    (current true false 4).tape=[false,true] ∧
    (current true false 5).tape=[true] ∧
    (current true false 6).tape=[] := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem dates :
    time false true 1=6 ∧ time false true 2=42 ∧
    time true false 1=82 ∧ time true false 2=94 ∧
    time true false 3=118 ∧ time true false 4=454 ∧ time true false 5=550 :=
  by decide +kernel

theorem cycle (j : Nat) :
    current true true (3*j)=current true true 0 ∧
    current true true (3*j+1)=current true true 1 ∧
    current true true (3*j+2)=current true true 2 := by
  induction j with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ j ih =>
    have e : current true true (3*(j+1))=current true true 0 := by
      rw [Nat.mul_succ,show 3*j+3=3*j+2+1 from rfl,current,successor,←current,ih.2.2]
      rfl
    have f : current true true (3*(j+1)+1)=current true true 1 := by
      rw [current,successor,←current,e]
      rfl
    refine ⟨e,f,?_⟩
    rw [show 3*(j+1)+2=3*(j+1)+1+1 from rfl,current,successor,←current,f]
    rfl

theorem productive (j : Nat) :
    let x := current true true (3*j)
    let y := current true true (3*j+1)
    let z := current true true (3*j+2)
    x.tape=[true,true] ∧ program.rules x.phase=[false,true] ∧
    y.tape=[true,false,true] ∧ program.rules y.phase=[true] ∧
    z.phase=target.mark ∧ z.tape=[false,true,true] := by
  rw [(cycle j).1,(cycle j).2.1,(cycle j).2.2]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem endless (i : Nat) :
    ¬CTS.halted (current true true i) ∧ ¬target.marked (current true true i) := by
  rcases (show i=3*(i/3) ∨ i=3*(i/3)+1 ∨ i=3*(i/3)+2 by omega) with e|e|e
  · rw [e,(cycle _).1]
    exact ⟨fun h => List.cons_ne_nil _ _ h,fun a => (by decide : (0:Nat)≠2) (congrArg Fin.val a.1)⟩
  · rw [e,(cycle _).2.1]
    exact ⟨fun h => List.cons_ne_nil _ _ h,fun a => (by decide : (1:Nat)≠2) (congrArg Fin.val a.1)⟩
  rw [e,(cycle _).2.2]
  exact ⟨fun h => List.cons_ne_nil _ _ h,fun a => Bool.false_ne_true (Option.some.inj a.2)⟩

variable (n : Nat) (a b : Bool)

private theorem finite (i : Nat) (l : i<6) :
    target.marked (current a b i) ↔ a≠b ∧ i=command a := by
  have h : ∀a b : Bool,∀j : Fin 6,
      ((current a b j.val).phase=target.mark ∧ (current a b j.val).tape.head?=some true) ↔
        a≠b ∧ j.val=command a := by decide +kernel
  exact h a b ⟨i,l⟩

theorem exactMark (i : Nat) : target.marked (current a b i) ↔ a≠b ∧ i=command a := by
  by_cases l : i<6
  · exact finite a b i l
  refine iff_of_false ?_ (fun e => by have := e.2;unfold command at this;split at this <;> omega)
  cases a <;> cases b
  · rw [show i=2+(i-2) by omega,current,state,plus]
    exact Queue.silent (p:=target) (c:=current false false 2) rfl _
  · rw [show i=3+(i-3) by omega,current,state,plus]
    exact Queue.silent (p:=target) (c:=current false true 3) rfl _
  · rw [show i=6+(i-6) by omega,current,state,plus]
    exact Queue.silent (p:=target) (c:=current true false 6) rfl _
  exact (endless i).2

theorem source : marked a b ↔ a≠b := by
  constructor
  · rintro ⟨i,h⟩
    exact ((exactMark a b i).mp h).1
  intro h
  exact ⟨_,(exactMark a b _).mpr ⟨h,rfl⟩⟩

theorem report (k : Nat) :
    Binary.Report (sender n a b) [2,1,0] 2 k 0 ↔ a≠b ∧ k=command a :=
  (Binary.markedStep (sender n a b) (p:=target) (loaded n a b)
    (Binary.start _ (p:=program) (w:=[a,b]) rfl) k).symm.trans (exactMark a b k)

theorem live (h : a≠b) : Flare.Focus.Path.live program [a,b] (command a+1) := by
  intro i l u
  have v := (exactMark a b _).mpr ⟨h,rfl⟩
  rw [current,state,show command a=i+(command a-i) by omega,plus] at v
  exact Queue.silent (p:=target) u _ v

theorem advancing (i : Nat) (l : Flare.Focus.Path.live program [a,b] (i+1)) :
    let q := sender n a b
    let x := current a b i
    let u := Binary.elapsed program [a,b] i
    Binary.State q x u ∧ Binary.parse q 3 (q.row u) i x.tape=true ∧
    ∃t,0<t ∧ (∀d,Binary.Move q [2,1,0] (q.row u) d ↔ d=t) ∧
      u+t=Binary.elapsed program [a,b] (i+1) ∧ Binary.State q (CTS.next x) (u+t) :=
  Binary.move (loaded n a b) rfl l

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
