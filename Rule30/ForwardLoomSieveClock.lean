import Rule30.ForwardLoomSieveLayout

/-! Recover all taps on the joined row. The selected tap is
exactly the single input cell of the receiver at the contact. -/
namespace Rule30.ForwardLoom.Sieve.Gate.Layout
open HiddenTile
open Ruler (frame)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

variable (p : Layout)

def clock : Clock where
  x := p.physical
  d := p.summit
  P := p.q.P
  E := p.q.E
  H := by
    intro i hi
    have g := p.range.2
    have l : p.q.d≤i+p.drift := by unfold summit at hi;omega
    rw [p.trace _ _ (by omega),p.initial _ (by omega),p.q.H _ l]
  B u := (p.summit-witness (2^(p.order+u))).toNat
  L u := by
    have z := behind (2^(p.order+u))
    have e := p.range
    have r := Int.ofNat_nonneg (2^(p.order+u))
    rw [p.speed,←Nat.pow_add,show p.summit-↑(p.summit-witness (2^(p.order+u))).toNat=
      witness (2^(p.order+u)) by omega]
    exact p.left.changes _

theorem selected : p.clock.tap p.k=p.ray := by
  apply Rightmost.unique (p.clock.change p.k)
  have h := p.q.change p.k
  change Rightmost (frame p.physical (p.q.P*2^p.k)) p.physical p.ray
  constructor
  · rw [p.trace _ _ (by omega),p.initial _ (by omega),
      show p.ray+p.drift=p.q.tap p.k by unfold drift;omega]
    exact h.1
  intro i hi
  rw [p.trace _ _ (by omega),p.initial _ (by omega)]
  exact h.2 _ (by unfold drift;omega)

theorem table (n : Nat) : p.clock.table n p.physical=p.q.table n p.q.x := by
  unfold Clock.table
  congr 1
  funext i
  change frame p.physical (p.q.P-1) (p.summit+1+↑i.val)=_
  have g := p.range.2
  rw [p.trace _ _ (by omega)]
  congr 1
  unfold summit
  omega

theorem loaded {a : CTS.Program} (h : p.q.Loaded a) : p.clock.Loaded a :=
  (p.table _).trans h

theorem moving : p.clock.tap p.k+↑p.t=p.point := by rw [p.selected,ray,Int.sub_add_cancel]

theorem contact (a : Nat) (l : p.t=p.q.P*a) :
    p.clock.row a (p.clock.tap p.k)=p.sample := by
  rw [p.selected]
  change frame p.physical (p.q.P*a) p.ray=_
  rw [←l,frame,ray,Int.sub_add_cancel,p.actual]

end Rule30.ForwardLoom.Sieve.Gate.Layout
