import Rule30.ForwardLoomBlinkEdit

/-! Put the final head itself two rays above the receiver cut.
The remaining upper field retains its full literal Queue data.
Preload two sites just below it to steer the physical transition. -/
namespace Rule30.ForwardLoom.Blink
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)

structure Mount where
  ref : Clock
  exponent : Nat
  power : ref.P=2^exponent
  t : Nat
  address : Nat

namespace Mount
variable (q : Mount) (e : Nat)

def shift := q.ref.tap (q.address+1)-ray q.t
def source : Row := fun i => q.ref.row e (i+q.shift)
def physical := start q.t (q.source e)
def summit := q.ref.d-q.shift

theorem limits : (stage q.t).edge≤ray q.t ∧ ray q.t≤q.summit := by
  constructor
  · have := (stage q.t).limits.1
    rw [align] at this
    omega
  unfold summit shift Clock.tap
  omega

theorem initial (i : Int) (h : ray q.t≤i) :
    q.physical e i=q.ref.row e (i+q.shift) := top q.t (q.source e) _ h

theorem translated (u : Nat) (i : Int) :
    run (q.source e) u i=run (q.ref.row e) u (i+q.shift) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem trace (u : Nat) (i : Int) (h : ray q.t≤i) :
    frame (q.physical e) u i=frame (q.ref.row e) u (i+q.shift) := by
  have b : ∀k≥ray q.t,q.physical e k=q.source e k := q.initial e
  rw [Ruler.same b _ _ h,frame,frame,q.translated]
  congr 1
  omega

theorem contact {u : Nat} (h : q.t=q.ref.P*u) :
    run (q.physical e) q.t (site q.t)=q.ref.row (e+u) (q.ref.tap (q.address+1)) := by
  have w := q.trace e q.t (ray q.t) (Int.le_refl _)
  rw [frame,show ray q.t+↑q.t=site q.t by unfold ray;omega,
    show ray q.t+q.shift=q.ref.tap (q.address+1) by unfold shift;omega] at w
  rw [w,Clock.add,←h]

def mounted : Clock where
  x := q.physical e
  d := q.summit
  P := q.ref.P
  E := e
  H := by
    intro i hi
    have h := q.limits.2
    rw [q.trace _ _ _ (by omega),q.initial _ _ (by omega)]
    exact (Focus.age q.ref e).H _ (by change q.ref.d≤_;unfold summit at hi;omega)
  B k := (q.summit-inspect (stage q.t).edge (2^(q.exponent+k))).toNat
  L k := by
    obtain ⟨a,b⟩ := q.limits
    have g := interior (stage q.t).edge (2^(q.exponent+k))
    rw [q.power,←Nat.pow_add,show q.summit-↑(q.summit-inspect (stage q.t).edge
      (2^(q.exponent+k))).toNat=inspect (stage q.t).edge (2^(q.exponent+k)) by omega]
    exact ((stage q.t).wall (preset q.t (q.source e))).changed _

theorem table (k : Nat) : (q.mounted e).table k (q.physical e)=q.ref.table k q.ref.x := by
  apply Eq.trans _ (Focus.agedTable q.ref e k)
  unfold Clock.table
  congr 1
  funext i
  change frame (q.physical e) (q.ref.P-1) (q.summit+1+↑i.val)=_
  have := q.limits.2
  rw [q.trace _ _ _ (by omega),show q.summit+1+↑i.val+q.shift=q.ref.d+1+↑i.val by
    unfold summit;omega]
  rfl

end Mount
end Rule30.ForwardLoom.Blink
