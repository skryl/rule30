import Rule30.WatchHeadCanalSluiceInstall

/-! The moving upper region is a loaded Fast clock for the full
table and all commands. The contact site is its actual head ray. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
open Compass.Pulse (Word)
open Ruler (frame)
open Fast (Clock)

structure Inlet where
  m : Nat
  t : Nat
  live : 0<t
  fits : t≤(station m).ticks
  ref : Clock
  address : Nat
  entry : Nat
  order : Nat
  power : ref.P=2^order

namespace Inlet
variable (q : Inlet)

def ray := port q.m q.t-↑q.t
def shift := q.ref.tap (q.address+1)-q.ray
def feed : Row := fun i => q.ref.row q.entry (i+q.shift)
def physical := attach q.m q.t q.feed
def summit := q.ref.d-q.shift


theorem limits : (station q.m).edge≤q.ray ∧ q.ray≤q.summit := by
  constructor
  · apply Int.le_trans (station q.m).limits.1
    have := q.fits
    unfold ForwardLoom.Balance.Station.ray ray port
    omega
  unfold summit shift Clock.tap
  omega

theorem waiting :
    Fresh q.m (run q.physical q.t) q.t :=
  (attached _ _ _ q.live).1

theorem base : Flare.Base q.physical (station q.m).edge 47 :=
  wall _ _ (y:=q.physical) q.fits q.waiting

theorem upper (i : Int) (h : q.ray≤i) :
    q.physical i=q.ref.row q.entry (i+q.shift) :=
  (attached q.m q.t q.feed q.live).2 0 (by omega) i
    (by unfold ray at h;omega)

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
    run q.physical q.t (port q.m q.t)=q.ref.row (q.entry+u) (q.ref.tap (q.address+1)) := by
  have w := q.trace q.t q.ray (Int.le_refl _)
  rw [frame,show q.ray+↑q.t=port q.m q.t by unfold ray;omega,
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
  B k := (q.summit-Flare.inspect (station q.m).edge (2^(q.order+k))).toNat
  L k := by
    obtain ⟨a,b⟩ := q.limits
    have g := Flare.interior (station q.m).edge (2^(q.order+k))
    rw [q.power,←Nat.pow_add,show q.summit-↑(q.summit-Flare.inspect
      (station q.m).edge (2^(q.order+k))).toNat=
      Flare.inspect (station q.m).edge (2^(q.order+k)) by omega]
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

theorem location : q.clock.tap (q.address+1)+↑q.t=port q.m q.t := by
  rw [selected,ray,Int.sub_add_cancel]

theorem signal {u : Nat} (e : q.t=q.ref.P*u) :
    q.clock.row u (q.clock.tap (q.address+1))=q.ref.row (q.entry+u) (q.ref.tap (q.address+1)) := by
  rw [Clock.row,frame,show q.clock.P*u=q.t from e.symm,q.location]
  exact q.contact e

end Inlet
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Sluice
