import Rule30.TrackSpoolSpindleSource

/-!
Three operations on physical eight-cell slots. A kept slot emits a
literal twelve-cell record and returns a new literal X byte. A
dropped slot emits the same record then physically clears both data
sites. A vacant slot keeps the two sites clear and emits twelve
zeros. No operation consults its eastern continuation.
-/
namespace Rule30.TrackSpool.Spindle.Pass
open HiddenTile (Strip)
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)
set_option maxHeartbeats 3500000

inductive Mode | keep | drop | vacant deriving DecidableEq, Repr

def now (m : Mode) (a : Bool) := if m=.vacant then none else some a
def after (m : Mode) (a : Bool) := if m=.keep then some a else none
def ink : Option Bool → Nat
  | none => 0x10
  | some a => letter a
def mark : Option Bool → Nat
  | none => 0
  | some a => record a

def stock : Mode → Nat
  | .keep => 0x563801
  | .drop => 0x563bc0
  | .vacant => 0x14d353
def sender : Mode → Nat
  | .vacant => 0x534
  | _ => 0x158e
def receiver : Mode → Nat
  | .keep => 0xe3
  | .drop => 0x2d8
  | .vacant => 0x1c

def Letter (x : Row) (j : Int) (u : Option Bool) := Strip x j 8 (ink u)
def Record (x : Row) (j : Int) (u : Option Bool) := Strip x j 12 (mark u)
def readX (x : Row) (j : Int) : Word :=
  if x (j+6) || x (j+7) then paper x j 8 else []
def readY (x : Row) (j : Int) : Word :=
  if x (j+8) || x (j+9) then paper x j 12 else []

def printed (f : Bool → Word) (a : Option Bool) := (a.map f).getD []

theorem table : ∀m : Mode,
    stock m<2^24 ∧ sender m<2^14 ∧ receiver m<2^10 ∧
    (∀k : Fin 14,(stock m).testBit (10+k.val)=(sender m).testBit k.val) ∧
    (Quotient.Delay.Select.advance (stock m) 7)%1024=receiver m ∧
    ∀a : Bool,ink (now m a)<256 ∧
      (Quotient.Delay.Select.advance (2^10*mark (now m a)+receiver m) 7)%256=ink (after m a) ∧
      ∀p : Fin 16,(Quotient.Delay.Select.advance
        (2^14*(2^8*p.val+ink (now m a))+sender m) 7)%4096=mark (now m a) := by
  intro m
  cases m <;> decide +kernel

variable {x : Row} {j : Int} {u : Option Bool} {m : Mode} {a : Bool}

theorem Letter.read (h : Letter x j u) : readX x j=printed input u := by
  have a : x (j+6)=(ink u).testBit 6 := h 6 (by decide)
  have b : x (j+7)=(ink u).testBit 7 := h 7 (by decide)
  rw [readX,a,b]
  cases u with
  | none => rfl
  | some v =>
    rw [if_pos (by cases v <;> decide)]
    exact X.literal h

theorem Record.read (h : Record x j u) : readY x j=printed output u := by
  have a : x (j+8)=(mark u).testBit 8 := h 8 (by decide)
  have b : x (j+9)=(mark u).testBit 9 := h 9 (by decide)
  rw [readY,a,b]
  cases u with
  | none => rfl
  | some v =>
    rw [if_pos (by cases v <;> decide)]
    exact Y.literal h

theorem Letter.clear (h : Letter x j u) (i : Nat) (l : i<4) : x (j+↑i)=false := by
  rw [h _ (by omega)]
  have q : ∀v : Option Bool,∀k : Fin 4,(ink v).testBit k.val=false := by
    intro v;cases v
    · decide
    rename_i b
    cases b <;> decide
  exact q u ⟨i,l⟩

theorem action (h : Letter x j (now m a)) (s : Strip x (j-24) 24 (stock m)) :
    Record (frame x 7) (j-14) (now m a) ∧ Letter (frame x 14) (j-24) (after m a) := by
  obtain ⟨_,c,d,f,p,g⟩ := table m
  have w : Strip x (j-14) 14 (sender m) := by
    intro i l
    rw [show j-14+↑i=j-24+↑(10+i) by omega,s _ (by omega)]
    exact f ⟨i,l⟩
  have r : Strip (frame x 7) (j-14-10) 10 (receiver m) := by
    rw [show j-14-10=j-24 by omega]
    exact (Quotient.Delay.Select.steps s 7).trim (by decide) p
  obtain ⟨v,l,u⟩ := HiddenTile.Restart.packed x (j+8) 4
  have y : Strip x (j+8-↑(8:Nat)) 8 (ink (now m a)) := by
    rw [show j+8-↑(8:Nat)=j by omega];exact h
  have b := HiddenTile.Pace.join y u (g a).1
  rw [show j+8-↑(8:Nat)=j by omega] at b
  have t := HiddenTile.Pace.join (l:=14) w b c
  have z : Record (frame x 7) (j-14) (now m a) :=
    (Quotient.Delay.Select.steps t 7).trim (by decide) ((g a).2.2 ⟨v,l⟩)
  have k := HiddenTile.Pace.join (l:=10) r z d
  have i : Strip (frame (frame x 7) 7) (j-14-↑(10:Nat)) 8 (ink (after m a)) := (Quotient.Delay.Select.steps k 7).trim (by decide) (g a).2.1
  rw [←Ruler.add,show j-14-↑(10:Nat)=j-24 by omega] at i
  exact ⟨z,i⟩

end Rule30.TrackSpool.Spindle.Pass
