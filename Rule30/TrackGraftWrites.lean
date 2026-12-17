import Rule30.TrackGraftInput

/-! For each individual pair of the input, follow its contribution
on both passes. The phase seen by a Y command is the phase after
all preceding Y records, measured on the same ordinary orbit. -/
namespace Rule30.TrackGraft
open DoubleRelay.Bobbin
open TrackBrake (clock stop)
set_option Elab.async false

variable {d i k : Nat} {p : Pair}

def Group.plane (g : Group d) := relative (install.row (unpack g.pairs)) d

theorem Group.segment (g : Group d) (e : g.pairs[i]?=some p)
    {y : Bool} (l : tickAt k y≤endTime d) :
    board g.plane (d+1) (tickAt k y) i y=(part (d+1) i k p).flatMap (code y) := by
  rw [plane,material,board_preserved _ l]
  exact component e l

theorem Group.left (g : Group d) (u : i≤g.pairs.length)
    {y : Bool} (l : tickAt k y≤endTime d) :
    snapshot g.plane (d+1) (tickAt k y) i y=(prior (d+1) k g.pairs i).flatMap (code y) := by
  rw [plane,material,mounted _ l]
  exact collection l u

theorem Group.writes (g : Group d) (e : g.pairs[i]?=some p) (l : k≤d+1) :
    let x := g.plane
    let X := tickAt k false
    let Y := tickAt k true
    let atSlot (t : Nat) (y : Bool) :=
      Code.shift (p:=Weave.program table) (Weave.slot true) (snapshot x (d+1) t i y).length
    Code.emit (atSlot X false) (board x (d+1) X i false)=board x (d+1) Y i true ∧
    Code.emit (atSlot Y true) (board x (d+1) Y i true)=board x (d+1) (tickAt (k+1) false) i false := by
  have a : i≤g.pairs.length := Nat.le_of_lt (List.getElem?_eq_some_iff.mp e).choose
  have u : tickAt k false≤endTime d := by unfold tickAt endTime stop clock;rw [Bool.toNat_false];omega
  have v : tickAt k true≤endTime d := by unfold tickAt endTime stop clock;rw [Bool.toNat_true];omega
  have r : tickAt (k+1) false≤endTime d := by unfold tickAt endTime stop clock;rw [Bool.toNat_false];omega
  dsimp only
  rw [g.left a u,g.left a v,g.segment e u,g.segment e v,g.segment e r]
  constructor
  · change Code.emit (Code.shift (p:=Weave.program table) (Weave.slot true)
      (Weave.input (prior (d+1) k g.pairs i)).length) (Weave.input (part (d+1) i k p))=_
    rw [Weave.length,Weave.fixed,Weave.written]
    exact middle _
  change Code.emit (phaseAt (prior (d+1) k g.pairs i)) _=_
  rw [←middle,cursor,(Weave.scanned _ _ _).2]
  have q := Weave.Machine.routed machine true
    (machine.walk true true (prior (d+1) k g.pairs i)).1 (part (d+1) i k p)
  rw [show Weave.scan table (machine.walk true true (prior (d+1) k g.pairs i)).1
      (script (part (d+1) i k p))=_ from q,g.routing l e]
  rfl

end Rule30.TrackGraft
