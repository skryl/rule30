import Rule30.ForwardLoomSparkResult

/-! A zero-age moving reader recovers the raw input from the
installed row. It can also check candidates on subsequent
strobe dates while the tested band is retained. -/
namespace Rule30.ForwardLoom.Spark.Mount
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Pulse (Word)

variable (q : Mount) (m : Nat)

def ref0 := Lens.stretch q.ref m 0
def view (x : Row) : Row := fun z => x (z-q.shift)

theorem parse (e n j : Nat) (w : Word) (l : precision j w≤rank q.command) :
    (q.ref0 m).parse (q.view ((q.clock m e).row n)) j w=true ↔
      (e+n)%2^(precision j w)=launch j w%2^(precision j w) := by
  let c := q.ref0 m
  have a := c.test (e+n) (launch j w) (precision j w)
  rw [show c.E=0 from rfl,Nat.zero_add] at a
  rw [←a,Clock.parse,Clock.check,Clock.check,Clock.band,Clock.band]
  apply forall_congr'
  intro z
  apply forall_congr'
  intro h
  have p : (q.ref0 m).tap (rank q.command)≤z := by
    rcases Nat.lt_or_eq_of_le l with v|v
    · exact Int.le_trans (Int.le_of_lt ((q.ref0 m).decreasing v)) (Int.le_of_lt h)
    rw [←v];exact Int.le_of_lt h
  have g : ray q.t≤z-q.shift := by
    rw [ref0,Lens.tap] at p
    unfold shift
    omega
  rw [view,q.traced m e n _ g,Int.sub_add_cancel]
  rfl

theorem original (u w : Word) (l : precision 0 w≤rank q.command) :
    (q.ref0 m).parse (q.view (q.clock m (launch 0 u)).x) 0 w=true ↔ u=w := by
  rw [←Clock.zero,q.parse _ _ _ _ _ l]
  exact Rotor.Front.Pair.Compass.Queue.Fast.comparison ..

end Rule30.ForwardLoom.Spark.Mount

namespace Rule30.ForwardLoom.Spark.Source
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (precision)
open Rotor.Front.Pair.Compass.Queue (launch)

theorem original (n : Nat) (w v : Word) (l : w.length=size n) (u : v.length≤size n) :
    let q := mount n
    (q.ref0 (selected n)).parse (q.view (code.row w)) 0 v=true ↔ w=v := by
  rw [encoded n w l]
  apply (mount n).original (selected n) w v
  change precision 0 v≤rank (index n)
  have h := margin n
  unfold precision rank
  omega

end Rule30.ForwardLoom.Spark.Source
