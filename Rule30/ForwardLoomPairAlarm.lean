import Rule30.ForwardLoomPairScan

/-! A fixed alphabet of transformations for two visits to each
literal bit. Every list, including the empty input, uses the same
encoding and stationary alarm. -/
namespace Rule30.ForwardLoom.PairRead
open Rotor.Front.Pair.Compass.Queue.Flare
open Switch (State Command applyTo build)
open Toggle (atSite)

def marked (w : Word) := Halts CTS.next goal.marked (CTS.initial prog w)
def initial (w : Word) := start (phase 0 w)
def commands (w : Word) :=
  pass read 0 w ++ pass (revisit (phase 0 w)) 0 w
def ops (w : Word) := build (commands w)
def encoding := Switch.code ops initial
def row (w : Word) := encoding.row w

theorem count (w : Word) : (commands w).length=2*w.length := by
  rw [commands,List.length_append,length,length]
  omega

theorem classification (w : Word) :
    marked w ↔ (commands w).foldl applyTo (initial w)=.first := by
  change Reach 0 w ↔ _
  rw [source,commands,List.foldl_append,confirmed,carried,initial]
  cases v : direct 0 w <;> simp [fires]

theorem encoded (w : Word) : row w=Switch.row (ops w) (initial w) :=
  Switch.encoded ops initial w

theorem exact (w : Word) : Prefix.alarm.eventually (row w) ↔ marked w := by
  rw [row,encoding,Switch.exact,ops,Switch.effect,classification]

theorem timing (w : Word) :
    (marked w → first (row w) (43472*w.length+16)) ∧
    (¬marked w → ¬rings (row w)) := by
  have h := Switch.report (commands w) (initial w)
  rw [count,show 21736*(2*w.length)+16=43472*w.length+16 by omega] at h
  rw [encoded,classification]
  exact h

def tail (u v : Word) :=
  pass read (phase 0 u) v ++ pass (revisit (phase 0 (u++v))) 0 (u++v)

def partialState (u v : Word) : State :=
  if direct 0 u then .first else (writes 0 u).foldl turn (initial (u++v))

theorem cut (u v : Word) : commands (u++v)=pass read 0 u++tail u v := by
  rw [commands,split,List.append_assoc,tail]

/-- At a physical prefix boundary the two register sites already
reflect the phase changes from every earlier generated pair. -/
theorem prefixState (u v : Word) :
    let i := atSite (Switch.front (Switch.coast (ops (u++v)).length) (build (tail u v)))
    let y := run (row (u++v)) (312*u.length)
    y (i+4)=decide (partialState u v=.first) ∧ y (i+2)=decide (partialState u v=.third) := by
  dsimp only
  rw [encoded,Switch.row,ops,cut,partialState,←carried,
    ←length read 0 u]
  exact Switch.observe _ _ (Switch.packet _ _)

end Rule30.ForwardLoom.PairRead
