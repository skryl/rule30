import Rule30.BobbinLogicReturnCyclerTwinPulseScan

/-! One release changes every unused counter at once. Residue four
freezes the suffix in a two-sweep loop. Residue three adds a high
before every marker in each subsequent three-sweep loop. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Scan
open Action (act rep)
open HiddenTile.Ivy.Fifo (Word line)
open Reel (ticks)
open Drift (Sends)
set_option Elab.async false

def residue (b : Bool) : Digit := if b then 3 else 4
def cursor (b : Bool) : Digit := if b then 4 else 0
def clock (b : Bool) : Tape := if b then [4,4,4] else [0,0]
def period (b : Bool) := (clock b).length

def mark (j : Nat) (d : Digit) := ticks 1 j ++ [d]
def block (b : Bool) (j : Nat) : Tape := if b then mark j 0 else [1]
def code (b : Bool) (j : Nat) (x : Bool) : Tape :=
  if b then (if x then [1] else mark j 4) else (if x then [2] else [0])

def row (b : Bool) (j y : Nat) (w : Word) :=
  rep (block b j) (y+1) ++ w.flatMap (code b j)

theorem installed (b : Bool) (y : Nat) (w : Word) :
    result (cursor b) y w=⟨cursor b,row b 0 y w⟩ := by
  have h : w.map (paint (cursor b))=w.flatMap (code b 0) := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [List.map_cons,List.flatMap_cons,ih]
      cases b <;> cases x <;> rfl
  rw [result,h]
  cases b <;> rfl

theorem bump (j : Nat) (d : Digit) (h : d=0 ∨ d=4) :
    Sends (clock true) (mark j d) (clock true) (mark (j+1) d) := by
  have u : Sends (clock true) [1] (clock true) [1] := by apply Reel.sound; decide +kernel
  have z : Sends (clock true) [d] (clock true) [1,d] := by
    rcases h with rfl|rfl <;> apply Reel.sound <;> decide +kernel
  rw [mark,mark,Reel.ticks_add,List.append_assoc]
  exact (Reel.copies u j).join z

theorem advanceBlock (b : Bool) (j : Nat) :
    Sends (clock b) (block b j) (clock b) (block b (j+1)) := by
  cases b
  · exact ⟨rfl,rfl⟩
  exact bump j 0 (.inl rfl)

theorem advanceBit (b x : Bool) (j : Nat) :
    Sends (clock b) (code b j x) (clock b) (code b (j+1) x) := by
  cases b <;> cases x
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact bump j 4 (.inr rfl)
  exact ⟨rfl,rfl⟩

theorem advanceWord (b : Bool) (j : Nat) (w : Word) :
    Sends (clock b) (w.flatMap (code b j)) (clock b) (w.flatMap (code b (j+1))) := by
  induction w with
  | nil => exact Sends.empty _
  | cons x w ih => exact (advanceBit b x j).join ih

theorem renew (b : Bool) (j y : Nat) (w : Word) :
    turns ⟨cursor b,row b j y w⟩ (period b)=⟨cursor b,row b (j+1) y w⟩ := by
  have h : Sends (clock b) (row b j y w) (clock b) (row b (j+1) y w) :=
    Sends.join (Scale.copies (advanceBlock b j) (y+1)) (advanceWord b j w)
  have e : cursor b :: act (row b j y w) (clock b)=clock b ++ [cursor b] := by
    rw [h.1]
    cases b <;> rfl
  rw [period,Scale.closes e,h.2]

theorem updates (b : Bool) (j y : Nat) (w : Word) :
    turns (result (cursor b) y w) (period b*j)=⟨cursor b,row b j y w⟩ := by
  induction j with
  | zero => exact installed b y w
  | succ j ih => rw [Nat.mul_succ,turns.add,ih,renew]

def picked (p : List Nat) (n : Nat) (b : Bool) := silent p ∧ phase n=residue b

theorem orbit {b : Bool} {p : List Nat} {n : Nat} (h : picked p n b)
    (y : Nat) (ns : List Nat) (j : Nat) :
    let w := literal y (p++n::ns)
    read w (stamp w (2*p.length+2+period b*j))=⟨cursor b,row b j y (queue ns)⟩ := by
  dsimp only
  rw [Fifo.exact,install,turns.add,readCount _ _ _ _ h.1,h.2,
    show 1+residue b=cursor b by cases b <;> rfl,updates]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Scan
