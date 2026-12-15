import Rule30.CompassGrowthCounterRaceSumDigits

/-!
Two finite-state point walkers on the nonnegative ray. Apart
from a station command at position zero, a walker knows its
own finite mode and whether the other walker is at the same
site. Each moves by at most one. The positions are external
observer memory. Neither walker writes to the Rule 30 row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase

inductive Mode where
  | idle
  | waiting (left : Fin 154)
  | outward (d : Fin 16)
  | pursuing
  | home (d : Fin 6)
  deriving DecidableEq, Repr

inductive Motion where | hold | east | west
  deriving DecidableEq, Repr

structure Point where
  place : Nat
  mode : Mode
  deriving DecidableEq, Repr

structure Pair where
  scout : Point
  courier : Point
  deriving DecidableEq, Repr

def ceil16 (t : Nat) := (5*t+15)/16
def floor6 (t : Nat) := 5*t/6

def gait : Mode → Mode × Motion
  | .idle => (.idle,.hold)
  | .waiting k =>
      (if k.val≤1 then .outward 0 else .waiting ⟨k.val-1,by omega⟩,.hold)
  | .outward k =>
      (.outward ⟨(k.val+1)%16,by omega⟩,
        if ceil16 (k.val+1)>ceil16 k.val then .east else .hold)
  | .pursuing => (.pursuing,.east)
  | .home k =>
      (.home ⟨(k.val+1)%6,by omega⟩,
        if floor6 (k.val+1)>floor6 k.val then .west else .hold)

def walk (p : Point) : Point :=
  let a := gait p.mode
  ⟨match a.2 with
    | .hold => p.place
    | .east => p.place+1
    | .west => p.place-1, a.1⟩

def dock : Pair := ⟨⟨0,.idle⟩,⟨0,.idle⟩⟩
def next (z : Pair) : Pair :=
  let turn := z.scout.place=z.courier.place ∧ z.courier.mode=.pursuing
  let motion := fun (w : Point) => walk (if turn then {w with mode := .home 0} else w)
  ⟨motion z.scout,motion z.courier⟩

def runWalk (z : Pair) : Nat → Pair
  | 0 => z
  | t+1 => next (runWalk z t)

def arm (z : Pair) : Pair :=
  if z.scout.place=0 ∧ z.scout.mode=.idle then
    {z with scout := ⟨0,.waiting 153⟩} else z

def launch (z : Pair) : Pair :=
  if z.courier.place=0 ∧ z.courier.mode=.idle then
    {z with courier := ⟨0,.pursuing⟩} else z

def clear (z : Pair) : Pair :=
  ⟨if z.scout.place=0 then dock.scout else z.scout,
    if z.courier.place=0 then dock.courier else z.courier⟩

def arrived (z : Pair) := decide (z.scout.place=0)

theorem local_step (p : Point) :
    (walk p).place≤p.place+1 ∧ p.place≤(walk p).place+1 := by
  unfold walk
  cases gait p.mode with
  | mk m a => cases a <;> dsimp <;> omega

theorem speed (z : Pair) :
    (next z).scout.place≤z.scout.place+1 ∧ z.scout.place≤(next z).scout.place+1 ∧
    (next z).courier.place≤z.courier.place+1 ∧ z.courier.place≤(next z).courier.place+1 := by
  dsimp [next]
  split
  · have f := local_step {z.scout with mode := .home 0}
    exact ⟨f.1,f.2,local_step {z.courier with mode := .home 0}⟩
  exact ⟨(local_step z.scout).1,(local_step z.scout).2,local_step z.courier⟩

theorem add (z : Pair) (u v : Nat) : runWalk z (u+v)=runWalk (runWalk z u) v := by
  induction v with
  | zero => rfl
  | succ v ih => rw [←Nat.add_assoc,runWalk,runWalk,ih]

theorem quiet (n : Nat) : runWalk dock n=dock := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runWalk,ih];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
