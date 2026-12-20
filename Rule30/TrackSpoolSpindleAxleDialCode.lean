import Rule30.TrackSpoolSpindleAxleDialTape

/-!
Compile all sixteen truth tables using a single XOR-updated operand,
three instructions selecting the incoming trit, and four instructions
reading the outgoing trit. The same coordinate that held the operand
now carries a newly computed bit that controls the suffix.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial
open Ruler (frame)
open Weighted (Op Q)
open Bank (Entry Opcode act eval calcBit)
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

def micro : Opcode → List Op × List Op
  | 0 => ([1,1,0],[2,0,2,0])
  | 1 => ([1,0,1],[0,2,0,1])
  | 2 => ([2,0,1],[0,2,0,1])
  | 3 => ([1,1,0],[1,2,0,1])
  | 4 => ([2,2,2],[0,2,0,1])
  | 5 => ([1,2,2],[0,2,0,1])
  | 6 => ([1,1,1],[0,2,0,1])
  | 7 => ([2,2,2],[2,2,0,1])
  | 8 => ([1,1,0],[0,2,0,1])
  | 9 => ([0,2,0],[0,2,0,1])
  | 10 => ([1,2,0],[0,2,0,1])
  | 11 => ([1,1,0],[2,2,0,1])
  | 12 => ([1,0,1],[1,2,0,1])
  | 13 => ([1,0,1],[2,2,0,1])
  | 14 => ([2,0,1],[2,2,0,1])
  | _ => ([1,1,0],[2,2,0,2])

def firstOps (f : Opcode) := (micro f).1.map Part.op
def lastOps (f : Opcode) := (micro f).2.map Part.op
def command (e : Entry) : Program := firstOps e.1 ++ .slot true e.2 :: lastOps e.1
def code (w : List Entry) := w.flatMap command
def which (f : Opcode) (b : Bool) := finish (firstOps f) (key b)
def update (e : Entry) (b : Bool) := pin true e.2 (which e.1 b)
def width (n : Nat) := 2644*n
def span (n : Nat) := 1752*n
def line (j : Int) (n : Nat) := j-↑(width n)
def place (j : Int) := j-1340
def datum (j : Int) := site (place j)

theorem table : ∀f : Opcode,
    cells (firstOps f)=978 ∧ cells (lastOps f)=1304 ∧
    ∀b : Bool,time (firstOps f) (key b)=648 ∧
      ∀d : Bool,let q := turn true d (which f b)
                time (lastOps f) q=864 ∧ finish (lastOps f) q=key (calcBit f b d) := by
  decide +kernel

theorem operation : ∀e : Entry, cells (command e)=2644 ∧
    ∀b,time (command e) (key b)=1752 ∧ finish (command e) (key b)=key (act e b) := by
  rintro ⟨f,d⟩
  revert f d
  decide +kernel

theorem wired : ∀b d,update (6,d) b=(b ^^ d) ∧ update (9,d) b=(!(b ^^ d)) ∧
    update (10,d) b=d ∧ update (5,d) b=(!d) := by decide +kernel

theorem selected : ∀f b d,act (f,!d) b≠act (f,d) b → update (f,d) b=act (f,d) b := by
  decide +kernel

theorem consumed : ∀f b d,act (f,!d) b≠act (f,d) b ↔
    which f b≠1 ∧ f≠0 ∧ f≠3 ∧ f≠12 ∧ f≠15 := by
  decide +kernel

theorem cost (w : List Entry) : cells (code w)=width w.length := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [code,List.flatMap_cons,←code,(plus _ _ 0).1,ih,(operation e).1,List.length_cons]
    unfold width;omega

theorem execute (w : List Entry) (b : Bool) :
    time (code w) (key b)=span w.length ∧ finish (code w) (key b)=key (eval w b) := by
  induction w generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons e w ih =>
    have t := ih (act e b)
    have z := (operation e).2 b
    rw [code,List.flatMap_cons,←code,(plus _ _ _).2.1,(plus _ _ _).2.2,
      z.1,z.2,t.1,t.2,Bank.eval,List.length_cons]
    unfold span
    exact ⟨by omega,rfl⟩

end Rule30.TrackSpool.Spindle.Axle.Dial
