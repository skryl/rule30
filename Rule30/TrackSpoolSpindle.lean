import Rule30.TrackSpoolQuotientDelaySelect
import Rule30.HiddenTileRestartGrowth
import Rule30.DoubleRelayBobbinTrackShape

/-!
Two local operations of the fixed eight-rule table. A literal
eight-cell X letter generates a twelve-cell Y record including
its switch zeros. A twelve-cell Y record generates an X letter.
These are ordinary Rule 30 cells, in descending spatial order.
The commands act at the leading X and Y records of a phase-zero
pass. No statement here resets the source phase or advances a tail.
-/
namespace Rule30.TrackSpool.Spindle
open HiddenTile (Strip)
open DoubleRelay.Bobbin
open HiddenTile.Ivy.Fifo (Word)
open Ruler (frame)

def letter (a : Bool) := if a then 64 else 128
def record (a : Bool) := if a then 256 else 512
def input (a : Bool) := Weave.letter a
def output (a : Bool) := Weave.record (some a)++Weave.record none
def paper (x : Row) (j : Int) (n : Nat) : Word :=
  List.ofFn fun i : Fin n => x (j+↑(n-1-i.val))

def X (x : Row) (j : Int) (a : Bool) := Strip x j 8 (letter a)
def Y (x : Row) (j : Int) (a : Bool) := Strip x j 12 (record a)
def write := 0x158e
def read := 0xe3

theorem maps (P : Word) (a : Bool) :
    Code.emit (p:=Track.Shape.table P) (Weave.slot false) (input a)=output a ∧
    Code.emit (p:=Track.Shape.table P) (Weave.slot false) (output a)=input a := by
  cases a <;> constructor <;> rfl

theorem table :
    (∀a : Bool,
      (Quotient.Delay.Select.advance (2^10*record a+read) 7)%256=letter a) ∧
    (∀a : Bool,∀p : Fin 16,
      (Quotient.Delay.Select.advance (2^14*(2^8*p.val+letter a)+write) 7)%4096=record a) ∧
    (Quotient.Delay.Select.advance 0x563801 7)%1024=read := by
  decide +kernel

variable {x : Row} {j : Int} {a : Bool}

theorem X.literal (h : X x j a) : paper x j 8=input a := by
  have g : paper x j 8=List.ofFn (fun i : Fin 8 => (letter a).testBit (8-1-i.val)) := by
    unfold paper
    congr 1
    funext i
    exact h _ (by omega)
  rw [g]
  cases a <;> decide

theorem Y.literal (h : Y x j a) : paper x j 12=output a := by
  have g : paper x j 12=List.ofFn (fun i : Fin 12 => (record a).testBit (12-1-i.val)) := by
    unfold paper
    congr 1
    funext i
    exact h _ (by omega)
  rw [g]
  cases a <;> decide

theorem X.send (h : X x j a) (s : Strip x (j-14) 14 write) :
    Y (frame x 7) (j-14) a := by
  obtain ⟨v,l,u⟩ := HiddenTile.Restart.packed x (j+8) 4
  have g : Strip x (j+8-↑(8:Nat)) 8 (letter a) := by
    rw [show j+8-↑(8:Nat)=j by omega];exact h
  have d := HiddenTile.Pace.join g u (by cases a <;> decide)
  rw [show j+8-↑(8:Nat)=j by omega] at d
  have p := HiddenTile.Pace.join (l:=14) s d (by decide)
  exact (Quotient.Delay.Select.steps p 7).trim (by decide) (table.2.1 a ⟨v,l⟩)

theorem Y.send (h : Y x j a) (s : Strip x (j-10) 10 read) :
    X (frame x 7) (j-10) a := by
  have p := HiddenTile.Pace.join (l:=10) s h (by decide)
  exact (Quotient.Delay.Select.steps p 7).trim (by decide) (table.1 a)

def stock := 0x563801

theorem both (h : X x j a) (s : Strip x (j-24) 24 stock) :
    Y (frame x 7) (j-14) a ∧ X (frame x 14) (j-24) a := by
  have f : Strip x (j-14) 14 write := by
    intro i l
    rw [show j-14+↑i=j-24+↑(10+i) by omega,s _ (by omega)]
    exact (by decide : ∀k : Fin 14,stock.testBit (10+k.val)=write.testBit k.val) ⟨i,l⟩
  have p := h.send f
  have q : Strip (frame x 7) (j-14-10) 10 read := by
    rw [show j-14-10=j-24 by omega]
    exact (Quotient.Delay.Select.steps s 7).trim (by decide) table.2.2
  have e := p.send q
  rw [←Ruler.add,show j-14-10=j-24 by omega] at e
  exact ⟨p,e⟩

end Rule30.TrackSpool.Spindle
