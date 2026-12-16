import Rule30.HiddenTileIvyTape

namespace Rule30.TagEight

/-!
An eight-command round appends according to the first letter
and discards two letters. A singleton can consume part of its
own appendant. It has a separate rule below.
-/
open HiddenTile.Ivy.Fifo (line table takeOne tick)
inductive Letter where
  | A | B | C | D
  deriving Repr, DecidableEq

open Letter
abbrev Tape := List Letter
abbrev Rules := Letter → Tape
abbrev Bits := List Bool

def one : Letter → Bits
  | A => [true,false,false,false]
  | B => [false,true,false,false]
  | C => [false,false,true,false]
  | D => [false,false,false,true]

def encode (v : Tape) : Bits := v.flatMap one

def action (p : Rules) : Nat → Bits
  | 0 => encode (p A)
  | 1 => encode (p B)
  | 2 => encode (p C)
  | 3 => encode (p D)
  | _ => []

def program (p : Rules) : CTS.Program := ⟨8,by decide,fun i => action p i.val⟩

def step (p : Rules) : Tape → Tape
  | [] => []
  | a::v => (v++p a).tail

def play (p : Rules) (v : Tape) : Nat → Tape
  | 0 => v
  | k+1 => step p (play p v k)

def stops (p : Rules) (v : Tape) := ∃ k, play p v k=[]

theorem proper (p : Rules) (a b : Letter) (v : Tape) :
    step p (a::b::v)=v++p a := rfl

theorem last (p : Rules) (a : Letter) : step p [a]=(p a).tail := rfl

theorem nonempty (v : Tape) : encode v=[] ↔ v=[] := by
  cases v with
  | nil => exact iff_of_true rfl rfl
  | cons a v => cases a <;> simp [encode, one]

def produce (p : Rules) (w : Bits) :=
  takeOne (action p 3) (takeOne (action p 2)
    (takeOne (action p 1) (takeOne (action p 0) w)))

def skip (w : Bits) :=
  takeOne [] (takeOne [] (takeOne [] (takeOne [] w)))

theorem write (p : Rules) (a : Letter) (v : Tape) :
    produce p (encode (a::v))=encode (v++p a) := by
  cases a <;> simp [produce,action,takeOne,encode,one]

theorem drop (v : Tape) : skip (encode v)=encode v.tail := by
  cases v with
  | nil => rfl
  | cons a v => cases a <;> simp [skip,encode,one,takeOne]

theorem group (p : Rules) (v : Tape) :
    skip (produce p (encode v))=encode (step p v) := by
  cases v with
  | nil => rfl
  | cons a v => rw [write,drop];rfl

theorem shift (p : Rules) (w : Bits) (k r : Nat) (l : r<8) :
    line (program p) w (8*k+r+1)=takeOne (action p r) (line (program p) w (8*k+r)) := by
  rw [tick]
  have e : table (program p) (8*k+r)=action p r := by
    change action p ((8*k+r)%8)=action p r
    rw [show (8*k+r)%8=r by omega]
  rw [e]

theorem round (p : Rules) (w : Bits) (k : Nat) :
    line (program p) w (8*(k+1))=skip (produce p (line (program p) w (8*k))) := by
  rw [show 8*(k+1)=8*k+7+1 by omega,shift p w k 7 (by decide),
    shift p w k 6 (by decide),shift p w k 5 (by decide),shift p w k 4 (by decide),
    shift p w k 3 (by decide),shift p w k 2 (by decide),shift p w k 1 (by decide),
    shift p w k 0 (by decide)]
  rfl

theorem trajectory (p : Rules) (v : Tape) (k : Nat) :
    line (program p) (encode v) (8*k)=encode (play p v k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [round,ih,group,play]

theorem sticky (p : Rules) (w : Bits) (i d : Nat)
    (h : line (program p) w i=[]) : line (program p) w (i+d)=[] := by
  induction d with
  | zero => exact h
  | succ d ih => rw [←Nat.add_assoc,tick,ih];rfl

theorem halts (p : Rules) (v : Tape) :
    Halts CTS.next CTS.halted (CTS.initial (program p) (encode v)) ↔ stops p v := by
  change (∃ i, line (program p) (encode v) i=[]) ↔ _
  constructor
  · rintro ⟨i,h⟩
    have e := sticky p _ i (7*i) h
    rw [show i+7*i=8*i by omega,trajectory,nonempty] at e
    exact ⟨i,e⟩
  rintro ⟨k,h⟩
  exact ⟨8*k, by rw [trajectory,h];rfl⟩

end Rule30.TagEight
