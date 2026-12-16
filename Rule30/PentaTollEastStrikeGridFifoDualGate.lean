import Rule30.PentaTollEastStrikeGridFifoDualPath

/-! A complete binary truth table on both stored bits, preserving the
fifth, empty packet. Each of the three modes merges one pair among
00, 01 and 10. At least two of these inputs have the same answer. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Dual
open Two.Feedback.Five (Held)
open Routing.Op (Pins)
open Block (Bit packet)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 650

abbrev Logic := Fin 16
def accept (f : Logic) (a b : Bool) := f.val.testBit (2*a.toNat+b.toNat)

def mode (f : Logic) : Station.Mode :=
  if accept f false false=accept f true false then .report
  else if accept f false false=accept f false true then .low
  else .high

def target (f : Logic) (j : Quint.Label) : Quint.Label :=
  let a := Two.Feedback.Five.packet j
  if j=0 then 3 else if accept f (a.testBit 7) (a.testBit 3) then 1 else 0
def card (f : Logic) : Station.Card :=
  ⟨mode f,fun p => target f ((mode f).addr p),false⟩

def cover (j : Quint.Label) : Station.Mode := if j=2 then .report else .high
def addr (j : Quint.Label) : Bool × Bool :=
  (decide (j=1 ∨ j=4),decide (j=2 ∨ j=3 ∨ j=4))

theorem table (f : Logic) (j : Quint.Label) :
    (card f).map ((cover j).image (addr j))=target f j :=
  by decide +revert +kernel

theorem slotMap (f : Logic) (j : Quint.Label) : Carries (card f).slot j (target f j) := by
  intro x y h
  have i : ∀a,(cover a).addr (addr a)=a := by decide +kernel
  have d : (mode f).list false=(cover j).list ((cover j).pin (addr j)) := by
    have g : ∀m a,(mode m).list false=(cover a).list ((cover a).pin (addr a)) := by decide +kernel
    exact g _ _
  have a : Held x (Two.Feedback.Control.Dense.load ((cover j).list ((cover j).pin (addr j)))
      ((card f).endTape y)) ((cover j).addr (addr j)) := by
    rw [i,←d]
    exact h
  have v := Station.Mode.header (m:=cover j) (p:=addr j) a
  have b := Splice.Signal.mapRun (f:=(card f).map)
    (y:=Toll.Gate.tail (skew (skew (skew y)))) v.2.2
  rw [table,Toll.frame] at b
  have q := triple (Toll.Gate.waitFor b)
  rw [more,more,Toll.frame,more] at q
  exact q

def decideBoth (f : Logic) (a : Bit) (u v : Bool) : Bit :=
  a.map fun b => accept f b (if b then v else u)

theorem routeBit (f : Logic) (a : Bit) (u v z : Bool) :
    East.output false (target f (packet a (second a u v))) z=Block.label (decideBoth f a u v) ∧
      Quint.high (Block.label (decideBoth f a u v))=a.isNone := by
  cases a with
  | none => decide +revert +kernel
  | some b => decide +revert +kernel

def reduce (f : Logic) (y : Row) :=
  East.circuit false (card f).slot (Block.path none Admission.allow (finish y))

theorem reducePins (f : Logic) {x y : Row} {n : Nat} (h : Pins x n y) :
    Pins (reduce f x) (524288+n) (reduce f y) := by
  have r := East.supplyPins (direct:=false) (card f).slot (Quint.primaryPins
    (packPins Drain.front (markerPins (packPins (Block.back none Admission.allow) (finishPins h)))))
  rw [Drain.lengths.1,Block.length,show 69537+(14915+(98296+(14915+(311336+(15289+n)))))=524288+n
    by omega] at r
  exact r

theorem combine (f : Logic) (a : Bit) (u v : Bool) {x y : Row}
    (h : Held x (reduce f y) (packet a (second a u v))) :
    Write.Round x y (packet none (decideBoth f a u v)) a.isNone := by
  have r := East.round (direct:=false) (y:=Block.path none Admission.allow (finish y))
    (slotMap f _) h
  rw [(routeBit _ _ _ _ _).1] at r
  have q := Block.round none Admission.allow r
  rw [Block.preserve,(routeBit _ _ _ _ false).2] at q
  exact q

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Dual
