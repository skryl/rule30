import Rule30.CompassBellApertureSevenSoundCensusClock
import Rule30.CompassBellApertureSevenSoundRelayCalibrate

/-! A common ray and receiver, translated to preserve both fixed
tails and the period-13 phase. The selector never occurs in a
time, location, control literal, or calibration parameter. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)
open Flare.Focus.Path (elapsed)

def time (v : Bits) := period v.length*wait v
def epoch (n : Nat) := period n*target n
def stations (v : Bits) := scale v.length*entry v (parity v)
def offset (v : Bits) := 40*stations v
def pin (v : Bits) := RelayGate.pin (time v) (sizeAt v.length)+533*↑(offset v)
def origin (n : Nat) := RelayGate.pin (epoch n) (sizeAt n)-↑(epoch n)
def release (v : Bits) := RelayGate.stage (time v) (sizeAt v.length)
def firstLoss (v : Bits) := Shell.date (release v) (offset v)

def feed (v : Bits) (b : Bool) : RelayGate.Controller where
  t := time v
  ref := ref v.length
  k := site v.length
  entry := gain v.length*entry v b
  order := Flare.Focus.orderOf (Fast.raw program)
  power := Flare.Focus.power (Fast.raw program)
  wires := switches v

def clock (v : Bits) (b : Bool) :=
  Balance.relocate (Bank.master (feed v b).clock (dial v.length) (entry v b)) (offset v)
def physical (v : Bits) (b : Bool) := view (feed v b).physical (offset v)
def start (v : Bits) (b : Bool) (i : Nat) :=
  period v.length*elapsed program (raw v b) i

variable (v : Bits) (b : Bool)

theorem fits : 533*stations v+time v=epoch v.length := by
  rw [stations,time,epoch,←Nat.mul_assoc,←pace,←Nat.mul_add,appointed]

theorem geometry : origin v.length+↑(time v)=pin v := by
  have h := fits v
  unfold origin pin offset RelayGate.pin RelayGate.zero RelayGate.port RelayGate.stage
    Shell.base Shell.distance Tower.Sentry.Canal.site
  omega

theorem delayed : 0<time v ∧ time v<release v ∧ release v<firstLoss v := by
  refine ⟨Nat.mul_pos (positive _) (ahead _),?_,?_⟩
  · unfold release RelayGate.stage RelayGate.ticks;omega
  unfold firstLoss Shell.date;omega

theorem loaded : (clock v b).Loaded program :=
  Balance.kept (Bank.loaded ((feed v b).loaded (equipped v.length)) _ _) _

theorem speed : (clock v b).P=period v.length :=
  Bank.rate (feed v b).clock (dial v.length) (entry v b)

theorem seed : (clock v b).E=entry v b ∧ (clock v b).x=physical v b := ⟨rfl,rfl⟩

theorem tap : (clock v b).tap (site v.length)=(feed v b).ray+533*↑(offset v) := by
  rw [clock,Balance.shiftedTap,Bank.tap,show site v.length=(feed v b).k from rfl,
    (feed v b).selected]

theorem position : (clock v b).tap (site v.length)+↑(time v)=pin v := by
  rw [tap,RelayGate.Controller.ray,RelayGate.Controller.mouth,pin]
  change RelayGate.pin (time v) (switches v).length-↑(time v)+_+_ = _
  rw [switchLength];omega

theorem fixed : (clock v b).tap (site v.length)=origin v.length :=
  by have h := position v b;have g := geometry v;omega

theorem localAt {i : Nat} (l : i≤index v.length) :
    ForwardLoom.Spark.Local ForwardLoom.Spark.empty (clock v b) i :=
  (feed v b).lit (dial v.length) (entry v b) (offset v) i
    (show 3*i+2≤3*index v.length+2 by omega) rfl (installed _ _ l)

end Rule30.Watched.Control.Seven.Edge.Sound.Census
