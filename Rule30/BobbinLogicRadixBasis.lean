import Rule30.BobbinLogicRadixSharp

/-! Three small words have the same five signatures after a cycle
through the twenty-five two-cursor addresses. They allow recursion
at every such address, including all five possible third cursors. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Radix
open Action (act below rep)
open Branch (jump weight Match)
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

abbrev Mode := Fin 3

def base (i : Mode) : Tape :=
  if i=0 then [1,1,2,2,4,3] else if i=1 then [0,0,4,3,4,1] else [1,4,3,4,4,2]

def port (j : Digit) : Tape := [0,0,j]

def mode (j : Digit) : Mode := if j=0 then 2 else if j=3 then 1 else 0

def copies (j : Digit) : Nat := if j=0 then 1 else if j=1 ∨ j=3 then 3 else 4

theorem base.valid (i : Mode) : jump (base i)=1 ∧ weight (base i)≠0 := by
  decide +revert +kernel

theorem copies.nonzero (j : Digit) : ¬5∣copies j := by decide +revert

def fits (i : Mode) (j : Digit) :=
  Match (below (rep (base i) 25) (port j)) (rep (base (mode j)) (copies j))

theorem base.profile (i : Mode) (j : Digit) : fits i j := by
  unfold fits Match
  decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Radix
