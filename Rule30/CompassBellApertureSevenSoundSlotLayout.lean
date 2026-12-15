import Rule30.CompassBellApertureSevenSoundSlotTime

/-! One uniform placement. The timing projection and calibration
ignore the data in the entire selected region. The literal rank
of the full word enters on the upper moving side. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open Rotor.Front.Pair.Compass.Queue
open Flare
open SparseTag (Bits)

private theorem agedRoom (q : Fast.Clock) (r : Int) (h : Focus.origin q r) (u : Nat) :
    Focus.origin (Focus.age q u) r :=
  ⟨h.1,fun i l => Focus.blank q r h (q.P*u) i l⟩

theorem room (n : Nat) : Focus.origin (basis n).ref Later.radius :=
  agedRoom (Focus.rawOrigin (Fast.raw Extended.prog)) _ (Focus.room _) (bank n).phase

def widthAt (n : Nat) := (Later.radius-(Later.ref.tap (site n)-origin n)).toNat
def feed (v : Bits) :=
  (basis (level v)).mount (gain (level v)*entry v) (gain (level v)*age v)
def strip (v : Bits) := Balance.spread (feed v) Later.radius (room (level v)) (offset v)
def code := Shell.encode strip
def clock (v : Bits) :=
  Balance.relocate (Bank.master (feed v).clock (dial (level v)) (entry v)) (offset v)
def physical (v : Bits) := view (feed v).physical (offset v)

variable (v : Bits)

theorem loaded : (clock v).Loaded Extended.prog :=
  Balance.kept (Bank.loaded ((feed v).loaded
    (Focus.agedLoaded _ _ (Focus.literal Extended.prog))) _ _) _

theorem rate : (clock v).P=period (level v) :=
  Bank.rate (feed v).clock (dial (level v)) (entry v)

private theorem prepared (q : Shell.Feed) (m e d : Nat) :
    let c := Balance.relocate (Bank.master q.clock m e) d
    c.E=e ∧ c.x=view q.physical d := ⟨rfl,rfl⟩

theorem seed : (clock v).E=entry v ∧ (clock v).x=physical v :=
  prepared (feed v) (dial (level v)) (entry v) (offset v)

theorem stepAt : (feed v).t=time v := by
  change Later.ref.P*(gain (level v)*age v)=_
  rw [time,period,Nat.mul_assoc]

theorem tap : (clock v).tap (site (level v))=(feed v).ray+533*↑(offset v) := by
  rw [clock,Balance.shiftedTap,Bank.tap]
  rw [show site (level v)=(feed v).k from rfl,(feed v).selected]

theorem position : (clock v).tap (site (level v))+↑(time v)=pin v := by
  rw [tap,Shell.Feed.ray,Shell.Feed.mouth,Shell.Feed.endAt,stepAt,pin]
  unfold Shell.base Shell.distance Tower.Sentry.Canal.site
  omega

theorem encoded : code.row v=physical v := by
  rw [code,Shell.encoded];rfl

theorem mount {b : Bool}
    (h : let n := level v
         let c := (basis n).ref
         c.row (gain n*(entry v+age v)) (c.tap (site n))=b) :
    Shell.At (physical v) (time v) (offset v) b := by
  dsimp only at h
  rw [Nat.mul_add] at h
  have e := Shell.across ((basis (level v)).aim
    (e:=gain (level v)*entry v) (u:=gain (level v)*age v) h) (offset v)
  rw [Nat.zero_add] at e
  rw [←stepAt];exact e

namespace Data
variable (a : Data) (p : Nat) (l : p≤a.m) (b : Bool)
include l

theorem fixed :
    let v := a.raw p b
    (clock v).tap (site (level v))=origin a.n := by
  have g := Frame.atPort (a.fits p l b)
  have z := position (a.raw p b)
  change origin a.n+_=pin (a.raw p b) at g
  dsimp only
  omega

theorem footprint : (code.data (a.raw p b)).length=widthAt a.n := by
  rw [code,Shell.width,strip,Balance.extent,←tap,a.fixed p l b]
  change (Later.radius-((Focus.age Later.ref (bank (level (a.raw p b))).phase).tap
    (site (level (a.raw p b)))-origin a.n)).toNat=_
  rw [Focus.location,a.readLevel p b l];rfl

theorem arrival :
    entry (a.raw p b)+age (a.raw p b)=if b then rank a.n else rank a.n+gap a.n p := by
  have h := a.stamp p l b
  rw [←a.constant p l] at h
  cases b
  · rw [entry,a.difference p l,Nat.add_right_comm]
    rw [entry] at h
    rw [h];rfl
  exact h

theorem entered :
    Shell.At (physical (a.raw p b)) (time (a.raw p b)) (offset (a.raw p b)) b := by
  apply mount
  dsimp only
  rw [a.readLevel p b l,a.arrival p l b]
  cases b
  · exact (calibration a.n p l).2
  exact (calibration a.n p l).1

theorem signal :
    let v := a.raw p b
    let c := clock v
    let x := code.row v
    c.row (age v) (c.tap (site a.n))=b ∧ run x (time v) (pin v)=b := by
  have h : run (physical (a.raw p b)) (time (a.raw p b)) (pin (a.raw p b))=b := (a.entered p l b).2
  dsimp only
  rw [encoded]
  refine ⟨?_,h⟩
  have g := position (a.raw p b)
  rw [a.readLevel p b l] at g
  rw [Fast.Clock.row,rate,(seed _).2,Ruler.frame,←time,g]
  exact h

theorem noParse :
    let v := a.raw p false
    let c := clock v
    ∀j r x,c.parse (c.row (age v)) j (r::x)=false := by
  have q : entry (a.raw p false)+age (a.raw p false)=rank a.n+gap a.n p :=
    a.arrival p l false
  have g := bad a.n p l
  rw [←q] at g
  exact SparseTag.Strike.Bad.excludes (c:=clock (a.raw p false)) g

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
