import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderSeparate
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestWire

/-!
Wire the actual signed-deadline bit into the four-cell adder.
Initial operands can be selected independently of the sign.
No preliminary external computation of the sign is required.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
open Carrier (ray)
open Ruler (frame)
open Zero (Pending)
set_option maxRecDepth 5600
set_option maxHeartbeats 2100000

def plan (j : Int) (w : Word) := view (compact w) (4-(j-193))
def prewire (x : Row) (j : Int) (t : Nat) (w : Word) :=
  Port.mount x (plan j w) j t
def startAt (j : Int) (n : Nat) := j-197+2*↑n
def seat (x : Row) (j : Int) (t : Nat) (w : Word) :=
  view (prewire x j t w) (startAt j (t+144))
def mount (x : Row) (T m : Nat) (w : Word) :=
  seat (Guard.beam x T m Guard.sense) (site T m Guard.sense.length)
    (epoch T m Guard.sense.length) w
def issue (T m : Nat) := West.date T m Guard.sense.length
def origin (T m : Nat) := startAt (site T m Guard.sense.length) (issue T m)

variable {x y : Row} {j : Int} {t n T L m : Nat} {v b : Bool} {w : Word}

theorem wired (l : ∀i,i<j-193 → frame y n i=plan j w i)
    (d : frame y n (j-193)=b) :
    Ready (view (frame y n) (j-197)) (compile w) (acc b) := by
  let z := view (frame y n) (j-197)
  have f (i : Int) (m : i<4) : z i=compact w i := by
    rw [show z i=frame y n (j-197+i) from rfl,l _ (by omega),plan,view,
      show 4-(j-193)+(j-197+i)=i by omega]
  refine ⟨fun i a=>(f _ (by omega)).trans (if_pos a),
    (f _ (by decide)).trans (if_neg (by decide)),
    (f _ (by decide)).trans (if_neg (by decide)),
    (f _ (by decide)).trans (if_neg (by decide)),?_⟩
  rw [view,show j-197+4=j-193 by omega,d];rfl

theorem fire (h : Pending x j (t+wait n v) true) (s : 12∣t) (w : Word) :
    Machine (seat x j t w) (t+144) (decide (n=0) && !v) w := by
  obtain ⟨l,d⟩ := Port.release h s (plan j w)
  have r : ray (seat x j t w) (t+144)=view (frame (prewire x j t w) (t+144)) (j-197) := by
    funext i
    rw [ray,seat,Guard.probe,view,startAt,show j-197+2*↑(t+144:Nat)+(i-↑(t+144:Nat))-↑(t+144:Nat)=
      j-197+i by omega]
  rw [Machine,r]
  exact wired l d

theorem sign (b : Bool) (l : 0<m) :
    (decide (m*(count Guard.sense b).toNat=0) && !Meter.value Guard.sense b)=(!b) := by
  have z : decide (m*(count Guard.sense b).toNat=0)=decide (count Guard.sense b=0) := by
    have := Guard.logic.1 b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.mul_eq_zero]
    omega
  rw [z]
  exact Guard.logic.2 b

theorem activate (h : Bank.Boot x T L b) (l : 0<m) (w : Word) :
    3∣issue T m ∧ Machine (mount x T m w) (issue T m) (!b) w := by
  obtain ⟨a,p⟩ := across h m Guard.sense (Guard.logic.1 _)
  have z := fire (Zero.pending p) a w
  rw [sign b l] at z
  exact ⟨by unfold issue West.date;omega,z⟩

theorem keep (x : Row) (T m : Nat) (w : Word) :
    Agree (view (mount x T m w) (-(origin T m))) x 0 := by
  intro i l
  have f := (ordered T 0).2.2.2
  have g : Dial.port T<0 := (Bank.distances T 0).2.2
  rw [view,mount,seat,view,origin,issue,West.date,Int.add_neg_cancel_left,
    prewire,Port.mount,Drive.board,if_neg (by unfold site;omega),
    Guard.beam,Meter.mount,if_neg (by omega)]

theorem Machine.west (h : Machine x t v w) (a : 3∣t) (i : Int)
    (l : i≤ -(↑(36*t+216*w.length:Nat):Int)) : x i=Three.wall i := by
  have f : Three.Tail (ray x t) (6*w.length) (0+t) := by
    intro k g
    rw [Three.edge,Three.fixed (by omega)]
    have z := h.left (-↑k) (by omega)
    rw [z,←exterior w _ (by omega),compact,if_pos (by omega)]
  have z := Three.rewindTail f (-i).toNat (by omega)
  simp only [Three.edge,ray,Rule30.run,Int.natCast_zero,Int.sub_zero,
    show -(↑(-i).toNat:Int)=i by omega] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder
