import Rule30.CompassBellApertureSevenSoundCensusStage

/-! Every bit string is admitted. A nonempty string is a selector
followed by ordinary data. For the empty string use the zero selector
and no additional data. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Census
open Rotor.Front.Pair.Compass.Queue
open SparseTag (Bits)

def mount (v : Bits) (b : Bool) := (feed v b).spread radius (space v.length) (offset v)
def strip (w : Bits) := mount w.tail (w.headD false)
def code := Shell.encode strip
def span (n : Nat) := (radius-((ref n).tap (site n)-origin n)).toNat
def answer (v : Bits) (b : Bool) := signal v b && (filter v.length).eval (input v)

variable (v : Bits) (b : Bool)

theorem encoded : code.row (b::v)=physical v b := by
  rw [code,Shell.encoded];rfl

theorem footprint : (code.data (b::v)).length=span v.length := by
  rw [code,Shell.width]
  change (mount v b).width=_
  rw [mount,RelayGate.Controller.extent,←tap,fixed]
  rfl

theorem readyAt : RelayGate.Ready (feed v b).physical (time v) (switches v) :=
  (feed v b).waiting

theorem contact :
    run (feed v b).physical (time v) (RelayGate.pin (time v) (sizeAt v.length))=signal v b := by
  have e : time v=(ref v.length).P*(gain v.length*wait v) := by rw [time,period,Nat.mul_assoc]
  have g := (feed v b).sense (u:=gain v.length*wait v) e
  change run _ (time v) (RelayGate.pin (time v) (switches v).length)=
    (ref v.length).row (gain v.length*entry v b+gain v.length*wait v)
      ((ref v.length).tap (site v.length)) at g
  rw [switchLength,←Nat.mul_add] at g
  rw [signal,master,Bank.tap,Bank.row]
  exact g

theorem read : run (code.row (b::v)) (time v) (pin v)=signal v b := by
  rw [encoded,physical,Sound.live,pin,view,Int.add_sub_cancel,contact]

theorem entered : Shell.At (physical v b) (release v) (offset v) (answer v b) := by
  have u := RelayGate.signal (f:=filter v.length) (v:=input v) (readyAt v b)
  have e : RelayGate.count (filter v.length)=sizeAt v.length := rfl
  rw [e,contact] at u
  have z := Shell.across u (offset v)
  rw [Nat.zero_add] at z
  exact z

theorem shared (i : Int) (l : i<pin v) :
    run (physical v true) (time v) i=run (physical v false) (time v) i := by
  have g : i-533*↑(offset v)<RelayGate.pin (time v) (switches v).length := by
    rw [switchLength];unfold pin at l;omega
  rw [physical,physical,Sound.live,Sound.live,view,view,readyAt v true _ g,readyAt v false _ g]

def wire (v : Bits) (j : Nat) :=
  RelayGate.wire (time v) (sizeAt v.length) j+533*↑(offset v)

theorem literal {u z : Bits} {a : Bool} (e : switches v=u++a::z) :
    run (code.row (b::v)) (time v+39*u.length) (wire v u.length)=a := by
  rw [encoded,physical,Sound.live,view,wire,Int.add_sub_cancel,←switchLength]
  exact RelayGate.literal (readyAt v b) e

end Rule30.Watched.Control.Seven.Edge.Sound.Census
