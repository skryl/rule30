import Rule30.WatchHeadCanalOscillatorSignal

/-! An equipped moving clock on the attached row. Every sender cell
on or east of the selected tap is retained in the moving frame. -/
namespace Rule30.Cable.Oscillator
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Ruler (frame)

structure Device where
  message : Message
  T : Nat
  fits : 30*message.duration≤T
  aligned : 4∣T

namespace Device
set_option maxRecDepth 4500
variable (q : Device)

def ref := q.message.ref
def address := q.message.address
def entry := q.message.entry
def order := q.message.order
def t := q.message.duration

theorem power : q.ref.P=2^q.order := q.message.power

def ray := home q.T+q.message.origin
def shift := q.ref.tap (q.address+1)-q.ray
def feed : Row := fun i => q.ref.row q.entry (i+q.shift)
def physical := attach q.T q.message.packet
def summit := q.ref.d-q.shift

theorem room : 30*q.t≤q.T := q.fits

theorem bounds : seam q.T≤q.ray := by
  have := q.room
  change seam q.T≤home q.T+(1-2*↑q.t)
  unfold seam home
  omega

theorem limits : Flare.site 0≤q.ray ∧ q.ray≤q.summit := by
  constructor
  · have a := q.bounds
    rw [seam,coordinate] at a
    unfold Flare.site;omega
  unfold summit shift Clock.tap
  omega

theorem waiting : Fresh q.T (run q.physical q.t) q.t :=
  fresh q.message.ready q.room _ (Nat.le_refl _)

theorem synced : calibrated q.physical q.T := openGate _ q.message.ready q.room

theorem base : Flare.Base q.physical (Flare.site 0) 47 := q.synced.armed.1

theorem upper (i : Int) (h : q.ray≤i) :
    q.physical i=q.ref.row q.entry (i+q.shift) := by
  rw [physical,attach,if_neg (by have := q.bounds;omega),translate,
    q.message.east _ (by unfold ray at h;omega)]
  change q.ref.row q.entry (i-home q.T+(q.ref.tap (q.address+1)-q.message.origin))=_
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

theorem location : q.clock.tap (q.address+1)+↑q.t=nose q.T q.t := by
  rw [selected]
  change home q.T+(1-2*↑q.t)+↑q.t=_
  unfold nose port
  omega

theorem contact : run q.physical q.t (nose q.T q.t)=q.message.pulse := by
  rw [physical,exposed _ _ (by have := q.room;omega)]
  exact q.message.contact

theorem delivered : run q.physical q.T (pin q.T)=q.message.pulse :=
  (arrival _ q.message.ready q.room q.message.phase q.aligned).trans q.message.contact

theorem signal : q.clock.row q.message.age (q.clock.tap (q.address+1))=q.message.pulse := by
  rw [Clock.row,frame,show q.clock.P*q.message.age=q.t from rfl,q.location]
  exact q.contact

theorem unchanged (u : Nat) (e : u<q.T) (i : Int) (h : i≤pin q.T) :
    run q.physical u i=run (idle q.T) u i :=
  untouched _ q.message.ready q.room q.message.live u e i h

theorem assembled (i : Int) (h : i≤home q.T-↑(28*q.t:Nat)) :
    q.physical i=idle q.T i := initial _ q.message.ready i h

end Device
end Rule30.Cable.Oscillator
