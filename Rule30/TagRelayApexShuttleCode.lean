import Rule30.TagRelayApexShuttleFIFO
import Rule30.TagRelayApexSpoolAlarm

/-! Nine periodic pin commands. There are 92 admitted clock/FIFO
pairs over 35 distinct reduced states. At every unperturbed visit
the selected action is exactly one Bobbin FIFO pop. -/
namespace Rule30.TagRelay.Apex.Pin.Shuttle
open ForwardLoom.Bobbin
open Fifo (State Digit pop)
open HiddenTile.Holly.Home.Sixteen (Nibble)
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000

abbrev Slot := Fin 9
def slot (n : Nat) : Slot := ⟨n%9,by omega⟩
def next (c : Slot) : Slot := ⟨(c.val+1)%9,by omega⟩
def empty := State.mk 3 []

def catalogue : List State := [empty,
  ⟨0,[0,2,3]⟩,⟨0,[0,4]⟩,⟨0,[1,1]⟩,⟨0,[1,2]⟩,⟨0,[1,2,3]⟩,
  ⟨0,[2,1]⟩,⟨0,[2,2]⟩,⟨0,[2,2,3]⟩,⟨0,[2,3,0]⟩,⟨0,[2,3,1]⟩,
  ⟨0,[2,3,2]⟩,⟨0,[3,0,1]⟩,⟨0,[3,1,1]⟩,⟨0,[3,1,2]⟩,⟨0,[3,2,1]⟩,
  ⟨0,[3,2,2]⟩,⟨0,[4,0]⟩,⟨0,[4,1]⟩,⟨0,[4,2]⟩,⟨1,[0,1]⟩,
  ⟨1,[1,1]⟩,⟨1,[1,2]⟩,⟨1,[1,3]⟩,⟨1,[2,1]⟩,⟨1,[2,2]⟩,
  ⟨1,[2,3]⟩,⟨1,[3,2]⟩,⟨1,[3,3]⟩,⟨2,[2]⟩,⟨2,[3]⟩,
  ⟨3,[]⟩,⟨4,[3,1,1]⟩,⟨4,[3,1,2]⟩,⟨4,[3,2,1]⟩,⟨4,[3,2,2]⟩]

def code (c : Slot) (i : Nibble) : Nat := [
  [6,32,35,4,30,31,0,33,3,25,2,19,34,0,7,18],
  [6,0,4,0,0,31,0,3,0,5,0,8,25,0,7,17],
  [10,0,4,0,0,31,0,0,3,25,0,6,1,0,7,11],
  [6,0,0,4,0,31,0,16,25,3,9,7,13,0,15,14],
  [6,0,0,4,0,31,0,3,0,21,12,7,25,0,22,24],
  [6,0,0,4,0,31,0,3,0,20,25,7,23,0,22,26],
  [6,0,0,4,0,31,0,3,0,27,21,7,25,0,28,26],
  [6,0,4,0,30,31,0,3,0,27,0,7,25,0,29,23],
  [6,0,4,0,30,31,0,3,0,25,0,7,29,0,28,0]
][c.val]![i.val]!

def used (c : Slot) (i : Nibble) := decide (code c i≠0)
def fifo (c : Slot) (i : Nibble) := catalogue[code c i]?.getD empty

def land (c : Slot) (j : Nibble) : Nibble := [
  [14,15,12,9,2,7,0,11,14,0,2,5,2,11,5,9],
  [14,11,15,5,5,8,9,5,15,11,2,0,2,0,5,12],
  [11,0,8,9,7,12,10,5,3,0,3,5,15,9,5,14],
  [11,10,3,5,5,7,9,0,11,15,12,7,3,0,5,14],
  [11,9,12,5,5,7,10,0,11,15,3,5,3,0,5,14],
  [11,12,10,5,5,7,14,0,11,15,3,5,3,0,5,9],
  [11,15,14,5,5,7,12,0,11,4,2,5,2,0,5,9],
  [11,0,12,5,5,7,9,5,11,4,2,5,2,0,5,14],
  [14,0,9,5,5,8,4,5,14,4,3,5,3,0,5,5]
][c.val]![j.val]!

def advance (c : Slot) (i : Nibble) (u : Bool) := land c (arrive i u)
def table (c : Slot) : Table := fun m u => advance c (encode m) u
def program : Stream.Program := fun n => Pin.command (table (slot n))

/-- On the six ordinary pair states, and while reading the first
two digits behind a growth event, the physical control is writable.
The original unedited transition is defined in every state. -/
def enabled (s : State) :=
  s.write==0 && [[1,1],[1,2],[2,1],[2,2],[4,1],[4,2],
    [1,2,3],[2,2,3],[2,3,1],[2,3,2]].contains s.ones

def digit (c : Slot) (s : State) (u : Bool) : Digit :=
  if u then 1 else if c=0 ∧ s.ones.head?≠some 2 then 4 else 2

def select (c : Slot) (s : State) (u : Bool) :=
  if enabled s then {s with ones:=digit c s u::s.ones.tail} else s

def execute (c : Slot) (s : State) (u : Bool) := pop (select c s u)

theorem next_slot (n : Nat) : slot (n+1)=next (slot n) := by
  apply Fin.ext
  change (n+1)%9=(n%9+1)%9
  omega

theorem repeating : Echo.Repeats program 9 := by
  intro n
  have a : slot (9+n)=slot n := by apply Fin.ext;change (9+n)%9=n%9;omega
  rw [program,program,a]

theorem duration : Stream.clock program 9=4877631 := rfl

theorem selected (c : Slot) (i : Nibble) :
    choose (table c) i=land c i := by
  rw [choose,table,advance,Pin.onto]

theorem empty_iff (c : Slot) (i : Nibble) (l : used c i=true) :
    i=5 ↔ (fifo c i).ones=[] := by decide +revert +kernel

theorem unique (c : Slot) (i j : Nibble) (a : used c i=true) (b : used c j=true) :
    fifo c i=fifo c j ↔ i=j := by decide +revert +kernel

theorem raw (c : Slot) (i : Nibble) (l : used c i=true)
    (a : enabled (fifo c i)=true) :
    sense i=decide ((fifo c i).ones.head?=some 1) := by decide +revert +kernel

theorem served (c : Slot) (i : Nibble) (l : used c i=true) :
    select c (fifo c i) (sense i)=fifo c i := by decide +revert +kernel

theorem closed (c : Slot) (i : Nibble) (u : Bool) (a : used c i=true)
    (l : enabled (fifo c i)=true ∨ u=sense i) :
    used (next c) (advance c i u)=true ∧
      fifo (next c) (advance c i u)=execute c (fifo c i) u := by decide +revert +kernel

end Rule30.TagRelay.Apex.Pin.Shuttle
