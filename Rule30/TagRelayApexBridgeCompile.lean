import Rule30.TagRelayApexBridge
import Rule30.TagRelaySixteenSwitchCompile

/-! One physical step of an arbitrary sixteen-state transition table
at a fixed site. The western program is independent of the initial
state. The charge is common to all tables, including permutations,
constant maps and singular maps of every intermediate rank. -/
namespace Rule30.TagRelay.Apex.Bridge
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Sixteen.Switch (Table)

def input (i : Nibble) : Nibble :=
  [1,5,11,2,15,6,0,3,14,13,10,9,4,12,8,7][i.val]!
def output (i : Nibble) : Nibble :=
  [0,12,13,1,10,4,3,9,15,14,5,2,7,6,8,11][i.val]!

theorem before (i : Nibble) : input (Cross.arrive i)=i := by decide +revert +kernel
theorem after (i : Nibble) : Lift.arrive (output i)=i := by decide +revert +kernel

def target (f : Table) : Table := fun i => output (f (input i))
def script (f : Table) := Sixteen.Switch.compile (target f)

theorem duration (f : Table) : date (script f)=541678 := by
  have e := Sixteen.Switch.geometry (target f)
  rw [date,script,e.1,e.2]

theorem state (f : Table) (i : Nibble) : station (script f) i=f i := by
  rw [station,script,Sixteen.Switch.correct,target,before,after]

theorem action (f : Table) {x y : Row} {i : Nibble}
    (h : Ready x (drive (script f) y) i) :
    Ready (run x 541678) y (f i) := by
  have r := send _ h
  rwa [duration,state] at r

/-- A command with the supplied state function literally exposed. -/
def compile (f : Table) : Command where
  cost := 541678
  positive := by decide
  state := f
  tape := drive (script f)
  send := action f
  same := by
    intro x y j a b
    exact same _ a (by rwa [duration])

theorem compiled (f : Table) : (compile f).cost=541678 ∧ (compile f).state=f := ⟨rfl,rfl⟩

theorem update (f : Table) {x y : Row} {i : Nibble}
    (h : Ready x ((compile f).tape y) i) :
    Ready (run x 541678) y (f i) := action _ h

end Rule30.TagRelay.Apex.Bridge
