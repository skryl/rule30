import Rule30.WatchHeadCanalDuplexInstall

/-! Align any dyadic raw clock on the common eastern ray. The raw
header, initial entry and all moving samples are preserved. -/
namespace Rule30.Cable.Duplex
open Rotor.Front.Pair.Compass.Queue
open Ruler (frame)
open Fast (Clock)
set_option maxRecDepth 4500

structure Inlet where
  K : Nat
  t : Nat
  ps : Program
  fits : t+ps.length=K
  ref : Clock
  address : Nat
  entry : Nat
  order : Nat
  power : ref.P=2^order

namespace Inlet
variable (q : Inlet)

def ray := Duplex.ray q.K
def shift := q.ref.tap (q.address+1)-q.ray
def feed : Row := fun i => q.ref.row q.entry (i+q.shift)
def physical := install q.K q.t q.ps q.feed
def summit := q.ref.d-q.shift

theorem limits : Flare.site 0≤q.ray ∧ q.ray≤q.summit :=
  ⟨room _,by unfold summit shift Clock.tap;omega⟩

theorem calibration : Oscillator.calibrated q.physical (T q.K) := calibrated q.feed q.fits

theorem base : Flare.Base q.physical (Flare.site 0) 47 :=
  q.calibration.armed.1

theorem upper (i : Int) (h : q.ray≤i) :
    q.physical i=q.ref.row q.entry (i+q.shift) :=
  by
    have g := Duplex.trace q.K q.t q.ps q.feed 0 i h
    rw [Ruler.origin,Ruler.origin] at g
    exact g

theorem translated (u : Nat) (i : Int) :
    run q.feed u i=run (q.ref.row q.entry) u (i+q.shift) := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem trace (u : Nat) (i : Int) (h : q.ray≤i) :
    frame q.physical u i=frame (q.ref.row q.entry) u (i+q.shift) := by
  have b : ∀k≥q.ray,q.physical k=q.feed k := q.upper
  rw [Ruler.same b _ _ h,frame,frame,translated]
  congr 1
  omega

theorem contact {u : Nat} (e : q.t=q.ref.P*u) :
    run q.physical q.t (point q.K q.t)=q.ref.row (q.entry+u) (q.ref.tap (q.address+1)) := by
  have w := q.trace q.t q.ray (Int.le_refl _)
  rw [frame,show q.ray+↑q.t=point q.K q.t from rfl,
    show q.ray+q.shift=q.ref.tap (q.address+1) by unfold shift;omega] at w
  rw [w,Clock.add,←e]

def clock : Clock where
  x := q.physical
  d := q.summit
  P := q.ref.P
  E := q.entry
  H := by
    intro i hi
    have h := q.limits.2
    rw [q.trace _ _ (by omega),q.upper _ (by omega)]
    exact (Flare.Focus.age q.ref q.entry).H _
      (by change q.ref.d≤_;unfold summit at hi;omega)
  B k := (q.summit-Flare.inspect (Flare.site 0) (2^(q.order+k))).toNat
  L k := by
    obtain ⟨a,b⟩ := q.limits
    have g := Flare.interior (Flare.site 0) (2^(q.order+k))
    rw [q.power,←Nat.pow_add,show q.summit-↑(q.summit-Flare.inspect
      (Flare.site 0) (2^(q.order+k))).toNat=
      Flare.inspect (Flare.site 0) (2^(q.order+k)) by omega]
    exact q.base.changed _

theorem selected : q.clock.tap (q.address+1)=q.ray := by
  apply Rightmost.unique (q.clock.change (q.address+1))
  have b := (Flare.Focus.age q.ref q.entry).change (q.address+1)
  rw [Flare.Focus.location] at b
  change Rightmost (frame q.physical (q.ref.P*2^(q.address+1)))
    q.physical q.ray
  constructor
  · rw [q.trace _ _ (by omega),q.upper _ (by omega),
      show q.ray+q.shift=q.ref.tap (q.address+1) by unfold shift;omega]
    exact b.1
  intro i hi
  rw [q.trace _ _ (by omega),q.upper _ (by omega)]
  exact b.2 _ (by unfold shift;omega)

theorem table (k : Nat) :
    q.clock.table k q.physical=q.ref.table k q.ref.x := by
  apply Eq.trans _ (Flare.Focus.agedTable q.ref q.entry k)
  unfold Clock.table
  congr 1
  funext i
  change frame q.physical (q.ref.P-1) (q.summit+1+↑i.val)=_
  have := q.limits.2
  rw [q.trace _ _ (by omega),show q.summit+1+↑i.val+q.shift=q.ref.d+1+↑i.val by
    unfold summit;omega]
  rfl

theorem loaded {p : CTS.Program} (h : q.ref.Loaded p) : q.clock.Loaded p :=
  (q.table _).trans h

theorem location : q.clock.tap (q.address+1)+↑q.t=point q.K q.t := by
  rw [selected];rfl

theorem signal {u : Nat} (e : q.t=q.ref.P*u) :
    q.clock.row u (q.clock.tap (q.address+1))=q.ref.row (q.entry+u) (q.ref.tap (q.address+1)) := by
  rw [Clock.row,frame,show q.clock.P*u=q.t from e.symm,q.location]
  exact q.contact e

end Inlet
end Rule30.Cable.Duplex
