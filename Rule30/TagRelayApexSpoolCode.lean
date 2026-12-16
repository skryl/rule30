import Rule30.TagRelayApexImprint
import Rule30.TagRelayApexTag

/-! A four-cursor cyclic-tag program with 32 admitted cursor/word
pairs. The incoming bit selects the whole appendant. The dictionary
is closed under suppressing any append, and under either bit on
the first and fourth cursors, with no change to future commands. -/
namespace Rule30.TagRelay.Apex.Pin.Spool
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (Word line takeOne)
open Serial (Edits)
set_option Elab.async false

abbrev Cursor := Fin 4
def cursor (n : Nat) : Cursor := ⟨n%4,by omega⟩
def next (c : Cursor) : Cursor := ⟨(c.val+1)%4,by omega⟩
def rules (c : Cursor) := Tag.bits (["01","0110","10",""][c.val]!)
def source : CTS.Program := ⟨4,by decide,rules⟩

def used (c : Cursor) (i : Nibble) :=
  ([0xcaa9,0xc929,0xdb25,0x9b29][c.val]! : Nat).testBit i.val

def tape (c : Cursor) (i : Nibble) := Tag.bits ([
  ["0","","","10110","","","","1","","110","","001","","","00110","010"],
  ["01","","","10","","","","","1001","","","0101","","","0110","011001"],
  ["0","","1","","","","","","110","11001","","0010110","101","","001","00110"],
  ["01","","","10","","","","","1001","100110","","010110","1010","","","0110"]
][c.val]![i.val]!)

/-- Landing label to next stationary phase. Only the cursor selects
one of these four maps. -/
def land (c : Cursor) (j : Nibble) : Nibble := [
  [15,5,8,5,8,5,5,14,11,14,0,3,0,0,5,3],
  [15,5,5,14,5,2,5,0,5,8,11,5,5,12,5,9],
  [3,5,9,3,5,5,15,5,5,0,12,8,5,11,5,15],
  [0,5,14,11,9,7,15,0,3,15,11,14,7,3,5,9]
][c.val]![j.val]!

def advance (c : Cursor) (i : Nibble) (u : Bool) := land c (arrive i u)
def table (c : Cursor) : Table := fun m u => advance c (encode m) u
def program : Stream.Program := fun n => Pin.command (table (cursor n))

def pop (c : Cursor) (u : Bool) : Word → Word
  | [] => []
  | _::w => if u then w++rules c else w

def legal (c : Cursor) (o : Option Bool) :=
  c.val=0 ∨ c.val=3 ∨ o≠some true
def Legal (e : Edits) := ∀n,legal (cursor n) (e n)

/-- An empty queue uses the high pin as a sentinel. On a nonempty
queue the raw value is exactly the first digit. -/
def front (w : Word) := w.head?.getD true

theorem next_cursor (n : Nat) : cursor (n+1)=next (cursor n) := by
  apply Fin.ext
  change (n+1)%4=(n%4+1)%4
  omega

theorem repeating : Echo.Repeats program 4 := by
  intro n
  have a : cursor (4+n)=cursor n := by apply Fin.ext;change (4+n)%4=n%4;omega
  rw [program,program,a]

theorem duration : Stream.clock program 4=2167836 := rfl

theorem selected (c : Cursor) (i : Nibble) :
    choose (table c) i=land c i := by
  rw [choose,table,advance,Pin.onto]

set_option maxHeartbeats 2000000 in
theorem sense_word (c : Cursor) (i : Nibble) (l : used c i=true) :
    sense i=front (tape c i) ∧ (i=5 ↔ tape c i=[]) ∧ (tape c i).length≤7 :=
  by decide +revert +kernel

set_option maxHeartbeats 2000000 in
theorem unique (c : Cursor) (i j : Nibble) (a : used c i=true) (b : used c j=true) :
    tape c i=tape c j ↔ i=j := by decide +revert +kernel

set_option maxHeartbeats 2000000 in
theorem closed (c : Cursor) (i : Nibble) (u : Bool) (a : used c i=true)
    (l : c.val=0 ∨ c.val=3 ∨ u=false ∨ sense i=true) :
    used (next c) (advance c i u)=true ∧
      tape (next c) (advance c i u)=pop c u (tape c i) := by decide +revert +kernel

theorem checked (c : Cursor) (i : Nibble) (o : Option Bool) (a : used c i=true)
    (l : legal c o) :
    let j := advance c i (o.getD (sense i))
    used (next c) j=true ∧ tape (next c) j=pop c (o.getD (sense i)) (tape c i) := by
  apply closed _ _ _ a
  rcases l with l|l|l
  · exact Or.inl l
  · exact Or.inr (Or.inl l)
  right;right
  cases o with
  | none => cases sense i <;> decide
  | some b => cases b <;> simp_all

theorem quiet : Legal Serial.quiet := fun _ => Or.inr (Or.inr (by simp [Serial.quiet]))
theorem erasures {e : Edits} (l : Retry.Erasures e) : Legal e :=
  fun n => Or.inr (Or.inr (l n))

theorem issued (c : Cursor) (w : Word) : pop c (front w) w=takeOne (rules c) w := by
  cases w with
  | nil => rfl
  | cons a w => cases a <;> rfl

end Rule30.TagRelay.Apex.Pin.Spool
