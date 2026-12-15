import Rule30.WatchHeadCanalCableMessage
import Rule30.WatchHeadCanalCableWatch

/-! Attach a standalone sender to any compatible station. Its
timing and launch rank remain those of the original clock. -/
namespace Rule30.Cable
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Ruler (frame)

structure Link where
  message : Message
  receiver : ForwardLoom.Balance.Station
  fits : 30*message.duration≤receiver.ticks

namespace Link
variable (q : Link)

def ref := q.message.ref
def address := q.message.address
def entry := q.message.entry
def order := q.message.order
def t := q.message.duration

theorem power : q.ref.P=2^q.order := q.message.power

def ray := anchor q.receiver+q.message.origin
def shift := q.ref.tap (q.address+1)-q.ray
def feed : Row := fun i => q.ref.row q.entry (i+q.shift)
def physical := join q.receiver q.message.packet
def summit := q.ref.d-q.shift

theorem room : 30*q.t≤q.receiver.ticks := q.fits

theorem bounds : q.receiver.ray≤q.ray := by
  have := q.room
  change q.receiver.ray≤anchor q.receiver+(1-2*↑q.t)
  unfold ForwardLoom.Balance.Station.ray anchor
  omega

theorem limits : q.receiver.edge≤q.ray ∧ q.ray≤q.summit := by
  constructor
  · exact Int.le_trans q.receiver.limits.1 q.bounds
  unfold summit shift Clock.tap
  omega

theorem waiting : Fresh q.receiver (run q.physical q.t) q.t :=
  fresh q.receiver q.message.ready q.room

theorem base : Flare.Base q.physical q.receiver.edge 47 := edge _ _

theorem upper (i : Int) (h : q.ray≤i) :
    q.physical i=q.ref.row q.entry (i+q.shift) := by
  rw [physical,join,if_neg (by have := q.bounds;omega),translate,
    q.message.east _ (by unfold ray at h;omega)]
  change q.ref.row q.entry (i-anchor q.receiver+(q.ref.tap (q.address+1)-q.message.origin))=_
  congr 1
  unfold shift ray
  omega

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
  B k := (q.summit-Flare.inspect q.receiver.edge (2^(q.order+k))).toNat
  L k := by
    obtain ⟨a,b⟩ := q.limits
    have g := Flare.interior q.receiver.edge (2^(q.order+k))
    rw [q.power,←Nat.pow_add,show q.summit-↑(q.summit-Flare.inspect
      q.receiver.edge (2^(q.order+k))).toNat=
      Flare.inspect q.receiver.edge (2^(q.order+k)) by omega]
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

theorem location : q.clock.tap (q.address+1)+↑q.t=site q.receiver q.t := by
  rw [selected]
  have := q.room
  change anchor q.receiver+(1-2*↑q.t)+↑q.t=_
  unfold anchor site
  omega

theorem contact : run q.physical q.t (site q.receiver q.t)=q.message.pulse :=
  (property q.receiver (x:=q.message.packet) q.room).trans q.message.contact

theorem signal : q.clock.row q.message.age (q.clock.tap (q.address+1))=q.message.pulse := by
  rw [Clock.row,frame,show q.clock.P*q.message.age=q.t from rfl,q.location]
  exact q.contact

theorem unchanged (u : Nat) (e : u<q.receiver.ticks) (i : Int) (h : i≤q.receiver.point) :
    run q.physical u i=run (idle q.receiver) u i :=
  untouched _ q.message.ready q.room q.message.live u e i h

theorem assembled (i : Int) (h : i≤anchor q.receiver-↑(28*q.t:Nat)) :
    q.physical i=idle q.receiver i := initial _ q.message.ready i h

end Link

namespace Message
variable (q : Message) (m : Nat) (g : 30*q.duration≤(Sluice.station m).ticks)

def mount (g : 30*q.duration≤(Sluice.station m).ticks) : Link :=
  ⟨q,Sluice.station m,g⟩

theorem history (u : Nat) :
    ForwardLoom.Scale.detector.fires (run (q.mount m g).physical u) ↔
      u=Sluice.report m ∧ q.pulse=true := by
  have h := Cable.history m q.ready g q.live q.phase u
  rw [q.contact] at h
  exact h

end Message
end Rule30.Cable
