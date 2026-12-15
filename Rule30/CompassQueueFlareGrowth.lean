import Rule30.CompassQueueFlareFocusSchedule

/-! One fixed four-phase program, with a line of descent that
reaches the marked phase only after unboundedly many generations. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)

def out : Word := [true,false,true,false,true,false]
def flag (b : Bool) : Word := [false,b,false,false]
def block (x : Bool) : Word := [true,false,x,false]

def program : Program where
  size := 4
  positive := by decide
  rules i := if i.val=0 then out else if i.val=1 then flag true else []

def target : Plan.Target where
  prog := program
  mark := ⟨3,by decide⟩
  width := 6
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then out else if i.val=1 then flag true else []).length≤6
    split
    · decide
    split <;> decide

def pairs : Nat → Word
  | 0 => []
  | n+1 => true::false::pairs n

def blocks (x : Bool) : Nat → Word
  | 0 => []
  | n+1 => block x ++ blocks x n

def tape (x : Bool) (n : Nat) (b : Bool) := blocks x n++flag b
def saved (b : Bool) := if b then flag true else []
def begin (w : Word) := initial program w
def atStep := state program
def Active (s : Config program) := ¬halted s ∧ ¬target.marked s
def Writes (s : Config program) :=
  s.tape.head?=some true ∧ program.rules s.phase=out

def Route (w : Word) (n : Nat) (s : Config program) :=
  atStep w n=s ∧ ∀ i<n,Active (atStep w i)

theorem Route.then {w u : Word} {n m : Nat} {s : Config program}
    (a : Route w n (begin u)) (b : Route u m s) : Route w (n+m) s := by
  have g (v : Nat) : atStep w (n+v)=atStep u v := by
    rw [atStep,state,plus,show iterateSource next _ _=_ from a.1]
    rfl
  refine ⟨by rw [g,b.1],?_⟩
  intro i h
  by_cases l : i<n
  · exact a.2 i l
  rw [show i=n+(i-n) by omega,g]
  exact b.2 _ (by omega)

theorem pairLength (n : Nat) : (pairs n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pairs,ih];omega

theorem blockLength (n : Nat) (x : Bool) : (blocks x n).length=4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [blocks,block,ih];omega

theorem length (x : Bool) (n : Nat) (b : Bool) : (tape x n b).length=4*n+4 := by
  simp [tape,blockLength,flag]

theorem append (n m : Nat) : pairs (n+m)=pairs n++pairs m := by
  induction n with
  | zero => simp [pairs]
  | succ n ih => rw [Nat.succ_add,pairs,pairs,ih];rfl

theorem more (n : Nat) : pairs n++out=pairs (n+3) := (append n 3).symm

theorem twin (n : Nat) : pairs (2*n)=blocks true n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,show 2*n+2=2+2*n by omega,append,ih];rfl

theorem four (a b x : Bool) (w : Word) :
    Route (a::b::x::false::w) 4
      (begin ((w++(if a then out else []))++saved b)) := by
  constructor
  · cases a <;> cases b <;> cases x <;>
      simp [atStep,state,begin,initial,iterateSource,next,program,saved,out,flag,List.append_assoc]
        <;> decide
  intro i l
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl
  · exact ⟨(by intro z;cases z),fun v => (by have e : (0:Nat)=3 := congrArg Fin.val v.1;omega)⟩
  · cases a <;> exact ⟨(by intro z;cases z),
      fun v => (by have e : (1:Nat)=3 := congrArg Fin.val v.1;omega)⟩
  · cases a <;> cases b <;> exact ⟨(by intro z;cases z),
      fun v => (by have e : (2:Nat)=3 := congrArg Fin.val v.1;omega)⟩
  cases a <;> cases b <;> cases x <;> exact ⟨(by intro z;cases z),
    fun v => (by have e : some false=some true := v.2;contradiction)⟩

theorem round (x : Bool) (w : Word) : Route (block x++w) 4 (begin (w++out)) := by
  have g := four true false x w
  rw [if_pos rfl,show saved false=[] from rfl,List.append_nil] at g
  exact g

theorem send (b : Bool) (w : Word) : Route (flag b++w) 4 (begin (w++saved b)) := by
  have g := four false b false w
  rw [if_neg (by decide),List.append_nil] at g
  exact g

theorem rotate (x : Bool) (n : Nat) (w : Word) :
    Route (blocks x n++w) (4*n) (begin (w++pairs (3*n))) := by
  induction n generalizing w with
  | zero => simp [Route,blocks,pairs,atStep,state,iterateSource,begin]
  | succ n ih =>
    rw [blocks,List.append_assoc,show 4*(n+1)=4+4*n by omega]
    apply (round x _).then
    rw [List.append_assoc,show 3*(n+1)=3+3*n by omega,append 3,←List.append_assoc w]
    apply ih

theorem generation (x : Bool) (n : Nat) (b : Bool) :
    Route (tape x n b) (4*(n+1)) (begin (pairs (3*n)++saved b)) := by
  rw [tape,Nat.mul_succ]
  exact (rotate x n _).then (send b _)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Growth
