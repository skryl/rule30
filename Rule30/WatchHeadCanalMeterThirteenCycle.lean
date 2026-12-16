import Rule30.WatchHeadCanalMeterThirteenTwoResult

/-! The same two-slot installation realizes (0,1,01) on ab1.
Three inputs continue forever. The first empty tape on the
remaining input coincides with a stationary vertical alarm. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
open Two (Data Start)
open Compass.Pulse (Word)
open Flare.Focus.Path (state plus successor)

def program : CTS.Program := ⟨3,by decide,fun i => match i.val with
  | 0 => [false]
  | 1 => [true]
  | _ => [false,true]⟩
def initial (p : Data) : Word := [p.1,p.2,true]
def current (p : Data) := state program (initial p)
def halt (p : Data) := Halts CTS.next CTS.halted (CTS.initial program (initial p))
def solo : Word := [true]
def pair : Word := [false,true]

def date (j : Nat) := 13*j+8
def turn (j : Nat) := 8+3*j

def two (x : Row) : Word :=
  if x (-3) then [] else if x 6 then solo else pair
def zero (x : Row) : Word := if x 1 then solo else pair
def one (x : Row) : Word := [x (-2)]

def alarm (y : Nat → Row) (t : Nat) :=
  3≤t ∧ y (t-3) (-3)=true ∧ y (t-2) (-3)=false ∧
    y (t-1) (-3)=false ∧ y t (-3)=true

def Live (y : Nat → Row) (j : Nat) :=
  two (y (date j))=solo ∧ zero (y (date j+5))=pair ∧ one (y (date j+12))=solo
def Stop (y : Nat → Row) (j : Nat) :=
  two (y (date j))=pair ∧ zero (y (date j+5))=solo ∧
    one (y (date j+12))=[false] ∧ two (y (date j+13))=[]

variable {p : Data}

theorem cycle (h : Two.positive p=false) (j : Nat) :
    (current p (turn j)).tape=solo ∧ (current p (turn j+1)).tape=pair ∧
    (current p (turn j+2)).tape=solo := by
  have g : current p (turn j)=current (false,false) 8 := by
    induction j with
    | zero =>
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> first | rfl | contradiction
    | succ j ih =>
      rw [show turn (j+1)=turn j+3 by unfold turn;omega,current,state,plus]
      change iterateSource CTS.next (current p (turn j)) 3=_
      rw [ih]
      rfl
  have f (k : Nat) : current p (turn j+k)=iterateSource CTS.next (current p (turn j)) k :=
    plus _ _ _
  rw [f 1,f 2,g]
  exact ⟨rfl,rfl,rfl⟩

theorem terminal :
    (current (true,true) 8).tape=pair ∧ (current (true,true) 9).tape=solo ∧
    (current (true,true) 10).tape=[false] ∧ (current (true,true) 11).tape=[] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem early (p : Data) (k : Nat) (l : k<11) : ¬CTS.halted (current p k) := by
  have a : ∀u v : Bool,∀i : Fin 11,(current (u,v) i.val).tape≠[] := by decide +kernel
  exact a p.1 p.2 ⟨k,l⟩

theorem endless (h : Two.positive p=false) (k : Nat) : ¬CTS.halted (current p k) := by
  by_cases l : k<8
  · exact early p k (by omega)
  let j := (k-8)/3
  obtain ⟨a,b,c⟩ := cycle h j
  have f : k=turn j ∨ k=turn j+1 ∨ k=turn j+2 := by unfold turn j;omega
  unfold CTS.halted
  rcases f with e|e|e
  · rw [e,a];decide
  · rw [e,b];decide
  rw [e,c];decide

theorem outcome (p : Data) : halt p ↔ Two.positive p=true := by
  constructor
  · rintro ⟨i,h⟩
    cases s : Two.positive p
    · exact False.elim (endless s i h)
    rfl
  intro h
  have v : p=(true,true) := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> first | rfl | contradiction
  subst p
  exact ⟨11,terminal.2.2.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
