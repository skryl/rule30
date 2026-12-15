import Rule30.ForwardLoomSpoolCode

/-! Keep the original period and all tap locations. The first
real Queue address is now 12z. The program table and every moving
parse predicate are unchanged by the shift of origin. -/
namespace Rule30.ForwardLoom.Spool
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Spark.Source (program)
open Spark (Local empty tap)
open Cadence (wait tapWait rowWait loadedWait)

theorem preserve (q : Clock) (t e : Nat) (a : q.E+t=e) (x : Row) (j : Nat) (v : Word) :
    (wait q t e).parse x j v=true ↔ q.parse x j v=true := by
  let r := precision j v
  let k := launch j v
  let z := wait q t e
  have g : t+z.offset k r=q.offset k r+2^r*t := by
    have b := z.offset_age k r
    rw [show z.E=q.E+t from a.symm,show q.E+t+1=q.E+1+t by omega,Nat.mul_add (2^r)] at b
    have := q.offset_age k r
    omega
  rw [Clock.parse,Clock.parse,Clock.check,Clock.check,Clock.band,Clock.band,tapWait,rowWait]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro l
  change (i≤q.d → x i=q.row (t+z.offset k r) i) ↔ (i≤q.d → x i=q.row (q.offset k r) i)
  rw [g,q.periodic _ _ _ _ l]

def clock (n : Nat) (w : Word) :=
  wait (Fold.clock n (older n w)) (delta n w) (launch (address n w) w)

variable (n : Nat) (w : Word)

theorem literal : (clock n w).Loaded program :=
  loadedWait _ _ _ (Fold.literal n (older n w))

theorem pace : (clock n w).P=Fold.period n := Fold.pace n _

theorem wrapped : board n w=(clock n w).x := by
  rw [board,Fold.wrapped]
  change _=(Fold.clock n (older n w)).row (delta n w)
  rw [Clock.row,Fold.pace];rfl

theorem rowAt (k : Nat) :
    (clock n w).row k=(Fold.clock n (older n w)).row (delta n w+k) :=
  rowWait _ _ _ _

theorem tapAt (k : Nat) : (clock n w).tap k=(Fold.clock n (older n w)).tap k :=
  tapWait _ _ _ _

namespace Past
variable {n : Nat} {w : Word}

theorem identical (p : Past n w) (x : Row) (j : Nat) (v : Word) :
    (clock n w).parse x j v=true ↔ (Fold.clock n (older n w)).parse x j v=true :=
  preserve _ _ _ p.startAge x j v

theorem light (p : Past n w) {k : Nat} (l : k≤Fold.index n) :
    Local empty (clock n w) k := by
  intro x v h
  rw [tap,tapAt]
  exact Fold.light n (older n w) p.former p.positive l _ _ ((p.identical ..).mp h)

theorem position (p : Past n w) :
    tap (clock n w) (Fold.index n)+↑(ticks n w)=pin n w := by
  rw [tap,tapAt]
  have a := Fold.position n (older n w) p.former p.positive
  have b := p.geometry
  have c := Fold.geometry n (older n w) p.former p.positive
  have d := p.total
  have e := Fold.sum n p.positive p.former
  unfold tap at *
  omega

end Past
end Rule30.ForwardLoom.Spool
