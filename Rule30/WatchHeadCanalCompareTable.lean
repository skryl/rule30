import Rule30.WatchHeadCanalCompareCone

/-! Three comparisons on one medium. The occupied period may
contain either defect or both. The second pass through the checker
toggles just the computed bit, leaving all other cells untouched. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare

inductive Op where
  | eq | ne | gt
  deriving DecidableEq, Repr

inductive Case where
  | left | right | both
  deriving DecidableEq, Repr

open Op Case

/-- Offsets from the zero-based origin of a period. -/
def ports : Op → Nat × Nat
  | .eq => (47,58)
  | .ne => (25,32)
  | .gt => (55,61)

/-- Tick and site offset of the computed bit. -/
def probe : Op → Nat × Nat
  | .eq => (46,41)
  | .ne => (61,19)
  | .gt => (151,15)

def truth : Op → Case → Bool
  | .eq, .both | .ne, .left | .ne, .right | .gt, .right => true
  | _,_ => false

def pin (o : Op) (s : Case) := !truth o s

def fuel (o : Op) (s : Case) :=
  let p := ports o
  let z := if s=.right then slab else slab ^^^ 2^(p.1-1)
  if s=.left then z else z ^^^ 2^(p.2-1)


/-- Local launch time on success, or a certified lock time. -/
def stop : Op → Case → Bool → Nat
  | .eq, .left,  false => 299
  | .eq, .right, false => 312
  | .eq, .both,  false => 154
  | .eq, .left,  true => 154
  | .eq, .right, true => 180
  | .eq, .both,  true => 195
  | .ne, .both, false => 104
  | .ne, _, false => 115
  | .ne, .both, true => 154
  | .ne, _, true => 91
  | .gt, .left, false => 234
  | .gt, .right, false => 206
  | .gt, .both, false => 260
  | .gt, .right, true => 208
  | .gt, _, true => 193

def duration (o : Op) (s : Case) (edit : Bool) := stop o s edit-(probe o).1


def verify (o : Op) (s : Case) (t z : Nat) :=
  let j := (probe o).2-1
  (z.testBit j == pin o s) &&
  inspect (stamp (truth o s)) (duration o s false) t z &&
  inspect (stamp (!truth o s)) (duration o s true) t (z ^^^ 2^j)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem checked (o : Op) (s : Case) :
    inspect (verify o s) (probe o).1 0 (fuel o s)=true := by
  cases o <;> cases s <;> decide +kernel

theorem bounds (o : Op) (s : Case) (v : Bool) :
    (probe o).1≤stop o s v ∧ stop o s v+16≤533 ∧
    0<(probe o).2 ∧ (probe o).1+(probe o).2≤533 := by
  cases o <;> cases s <;> cases v <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare
