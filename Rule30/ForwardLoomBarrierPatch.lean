import Rule30.ForwardLoomBarrierLength

/-! An explicit finite interval edit at one tick of the
comparison. It changes the raw reader by copying a complete
reference band. The remainder of the new orbit is ordinary. -/
namespace Rule30.ForwardLoom.Barrier
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock precision)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Scale (detector pin)

variable (c : Clock) (j : Nat) (w : Word) (t : Nat) (x : Row)

def patch : Row := fun i =>
  let r := i-↑t
  let k := precision j w
  if c.tap k<r ∧ r≤c.d then c.row (c.offset (launch j w) k) r else x i

theorem range (i : Int) (h : patch c j w t x i≠x i) :
    c.tap (precision j w)+↑t<i ∧ i≤c.d+↑t := by
  unfold patch at h
  dsimp only at h
  split at h
  · omega
  contradiction

theorem read :
    c.parse (fun i => patch c j w t x (i+↑t)) j w=true := by
  rw [Clock.parse,Clock.check,c.band]
  intro r l u
  simp only [patch,Int.add_sub_cancel,if_pos (And.intro l u)]

theorem silent {w : Weave.Script} {k u : Nat} {B : Int} {x y : Row}
    (q : Balance.Setup x w k) (g : pin w+591≤B)
    (l : 0<u) (a : ∀i,i<B → y i=run x u i) (z : ¬detector.eventually x) :
    ¬detector.eventually y :=
  fun h => z ((continuation q g l a (fun t _ e => z ⟨t,e⟩)).mp h)

end Rule30.ForwardLoom.Barrier
