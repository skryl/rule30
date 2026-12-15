import Rule30.CompassBellApertureSevenSoundParityProof

/-! The installed age above the selected ray depends only on
the literal starting rank. The ordinary generation scan supplies
the fitting time and the horizontal translation. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Balance
open Rotor.Front.Pair.Compass.Queue
open ForwardLoom.Lens (stretch)
open Frame (factorP)
open SparseTag (Bits)

def time (v : Bits) := period*age v
def stages (v : Bits) := 13*(ref.P*(upper (visits v)-age v))
def offset (v : Bits) := 40*stages v
def origin (k : Nat) := Later.line (period*upper k)
def widthAt (k : Nat) := (radius-(ref.tap (site k)-origin k)).toNat
def first (v : Bits) := Shell.date (time v) (offset v)
def pin (v : Bits) := Shell.base (time v) (offset v)+33
def feed (v : Bits) := (basis (visits v)).mount (factorP*entry v) (factorP*age v)
def strip (v : Bits) := spread (feed v) radius (room (visits v)) (offset v)
def code := Shell.encode strip
def clock (v : Bits) := relocate (stretch (feed v).clock 433 (entry v)) (offset v)
def physical (v : Bits) := view (feed v).physical (offset v)

variable (v : Bits)

theorem loaded : (clock v).Loaded program := by
  have h := (feed v).loaded (loadedRef _)
  exact kept ((ForwardLoom.Lens.table (feed v).clock 433 (entry v) (Fast.raw program).length).trans h) _

theorem timing : (clock v).P=period ∧ (clock v).E=entry v ∧
    (clock v).x=physical v := ⟨rfl,rfl,rfl⟩

theorem stepAt : (feed v).t=time v := by
  change ref.P*(factorP*age v)=_
  rw [time,period,Nat.mul_assoc]

theorem tap : (clock v).tap (site (visits v))=(feed v).ray+533*↑(offset v) := by
  rw [clock,shiftedTap,ForwardLoom.Lens.tap]
  exact congrArg (fun i : Int => i+(533:Int)*↑(offset v)) (feed v).selected

theorem position : (clock v).tap (site (visits v))+↑(time v)=pin v := by
  rw [tap,Shell.Feed.ray,Shell.Feed.mouth,Shell.Feed.endAt,stepAt,pin]
  unfold Shell.base Shell.distance Tower.Sentry.Canal.site
  omega

theorem encoded : code.row v=physical v := by
  rw [code,Shell.encoded]
  rfl

namespace Final
variable {v : Bits} {b : Bool} (h : Final v b)
include h

theorem fits : 533*stages v+time v=period*upper (visits v) := by
  have a := Nat.sub_add_cancel (Nat.le_of_lt h.bound.2)
  have e : 533*stages v=period*(upper (visits v)-age v) := by
    rw [stages,period,Frame.factorEq,Nat.mul_assoc ref.P,Nat.mul_left_comm ref.P 6929]
    omega
  rw [time,e,←Nat.mul_add,a]

theorem fixed : (clock v).tap (site (visits v))=origin (visits v) := by
  have g := Frame.atPort h.fits
  have z := position v
  change Later.line _+_=pin v at g
  unfold origin
  omega

theorem footprint : (code.data v).length=widthAt (visits v) := by
  rw [code,Shell.width,strip,extent,←tap,h.fixed]
  change (radius-((Flare.Focus.age ref (phase (visits v))).tap (site (visits v))-origin _)).toNat=_
  rw [Flare.Focus.location];rfl

theorem entered : Shell.At (physical v) (time v) (offset v) b := by
  have a := selected (visits v) b
  rw [←h.date,Nat.mul_add] at a
  have z := Shell.across ((basis (visits v)).aim (e:=factorP*entry v) (u:=factorP*age v) a) (offset v)
  rw [Nat.zero_add] at z
  rw [←stepAt]
  exact z

theorem signal :
    let c := clock v
    let x := code.row v
    c.row (age v) (c.tap (site (visits v)))=b ∧ run x (time v) (pin v)=b := by
  have a : run (physical v) (time v) (pin v)=b := h.entered.2
  rw [encoded]
  refine ⟨?_,a⟩
  rw [Fast.Clock.row,(timing v).1,(timing v).2.2,Ruler.frame,←time,position]
  exact a

end Final
end Rule30.Watched.Control.Seven.Edge.Sound.Balance
