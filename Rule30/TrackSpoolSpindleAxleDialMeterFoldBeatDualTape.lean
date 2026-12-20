import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualFreeze

/-!
The same contract holds when the register duration and release
come from an arbitrary signed scan. Initial data outside a finite
stationary program still fit a fixed pair of periodic backgrounds.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
open HiddenTile.Restart (Past)
open LampStop.Borrow.Toggle
open Guard (nominal length)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4100

variable {x y : Row} {j p : Int} {T L : Nat} {w : ListOf} {b : Bool}

theorem westOf (a : 12∣T) (u : j%2=0) (h : Past (Contact.launch y) p) (e : p≤7) :
    Past (entry x y j T) (p-584-4*↑(nominal T)) := by
  let s := Guard.edge j T
  let q := p-(204-s)
  have c : s%2=0 := by unfold s Guard.edge Guard.west;omega
  have z : Past (receiver s y) q := by
    intro i l
    rw [receiver,view,h _ (by unfold q at l;omega),show (7-(s-197)+i)%2=i%2 by omega]
  have d := Zero.background z (j:=s-197) (T:=44) (by unfold q;omega) (by decide) drive
  have v : Past (target s (receiver s y)) (q-132) := by
    intro i l
    rw [target,if_pos (by unfold q at l;omega)]
    exact d _ (by omega)
  have k := Drive.background (j:=s) (T:=nominal T) v (by unfold q;omega)
    (by unfold nominal;omega) (Guard.line x j (length T))
  intro i l
  change lane x (receiver s y) j T (s-197-7+↑(date T)+i)=_
  have f := k (s-197-7+↑(date T)+i) (by unfold q date;omega)
  rw [show (s-197-7+↑(date T)+i)%2=i%2 by unfold date nominal;omega] at f
  exact f

theorem eastOf (x y : Row) (j : Int) (T : Nat) (i : Int) (l : j≤offset j T+i) :
    entry x y j T i=x (offset j T+i) := by
  rw [entry,view,row,lane,mount,Drive.board,
    if_neg (by unfold Guard.edge Guard.west;omega),Guard.line,if_neg (by omega)]

theorem exteriors (v : List Write.Op) (n : Nat) (d : Bool) :
    let z := board (Contact.program v) n d
    Past z (-2723-1152*↑v.length) ∧
      Pulse.Blank z (294+20*↑(1024*n+d.toNat:Nat)) := by
  refine ⟨?_,?_⟩
  · have a := westOf (x:=train 56 (1024*n+d.toNat)) (j:=56) (T:=0) (by decide)
      (by decide) (Contact.finite_west v) (by omega)
    rw [show -411-1152*↑v.length-584-4*↑(nominal 0)=(-2723:Int)-1152*↑v.length by
      rw [show nominal 0=432 by rfl]; omega] at a
    exact a
  intro i l
  have g : offset 56 0= -222 := by decide
  rw [board,eastOf _ _ _ _ _ (by omega)]
  exact empty _ _ (by unfold tap;omega)

def scaled (x y : Row) (T : Nat) (w : ListOf) :=
  entry (Meter.mount x T (cap (chain 128 w))) y (site T 128 w.length) (epoch T 128 w.length)
def bias (T l : Nat) := offset (site T 128 l) (epoch T 128 l)
def home (z : Row) (T l : Nat) := view z (-(bias T l))

theorem signed (h : Bank.Boot x T L b) (d : 0≤count w b) (y : Row) :
    Journey (scaled x y T w) y (epoch T 128 w.length) (count w b).toNat (Meter.value w b) := by
  obtain ⟨a,u⟩ := across h 128 w d
  exact both (Zero.pending u) a y

theorem signedTrial (h : Bank.Boot x T L b) (d : 0<count w b) (y : Row) :
    let z := trial (scaled x y T w) (epoch T 128 w.length)
    Contact.Landed z y false 2 ∧ Frozen z (count w b).toNat (Meter.value w b) := by
  obtain ⟨a,u⟩ := across h 128 w (Int.le_of_lt d)
  exact (freeze (Zero.pending u) a y (by omega)).2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual
