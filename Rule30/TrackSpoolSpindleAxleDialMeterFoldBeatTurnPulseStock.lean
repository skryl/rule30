import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulsePersist
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnSigned

/-!
Run the counter from the first tick while the signed tape is still
executing. Its generated q2 controls a physical write at a poll
fixed by the length of that tape alone.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open LampStop.Borrow.Toggle
open HiddenTile.Restart (Past)
open Zero (Pending)
set_option maxHeartbeats 1550000
set_option maxRecDepth 5900

def coupled (z w : Row) (e : Int) (T : Nat) (u : ListOf) (p x y : Bool) :=
  patch (Stock.coupled z w e T u x y) p
def test (u : ListOf) (b : Bool) := decide (Meter.count u b=0) && !Meter.value u b

structure Link (s z w : Row) (e : Int) (T : Nat) (u : ListOf) (b p x y : Bool) : Prop where
  keeps : Agree (Stock.copy s T u.length) z 0
  ends : ∀v,w=Contact.program v → Past s (-415-1152*↑v.length) ∧
    Rule30.Pulse.Blank s (Stock.endAt e (Stock.port T u.length) (Stock.start T u.length))
  run : Running s w (Stock.polls T u.length+(Meter.count u b).toNat) (Meter.value u b) p x y
  enable : pin s (Stock.polls T u.length)=(p ^^ test u b)

variable {z w s : Row} {T n L : Nat} {e : Int} {u : ListOf} {p x y b : Bool}

theorem attached {j : Int} (g : Rule30.Pulse.Blank z e) (l : j≤e)
    (h : Pending z j (T+wait (128*n) b) true) (a : 12∣T)
    (w : Row) (p x y : Bool) :
    Running (patch (Stock.fit z w j e T x y) p) w (Stock.leadTime T+n) b p x y := by
  have q := Stock.entry (Stock.blank g l T) (Stock.bound l T) w x y (Stock.sync h a)
  exact ⟨quiet (Stock.control g l h a w x y).land p,ensure q rfl rfl rfl p⟩

theorem marked (h : Running s w (n+(Meter.count u b).toNat) (Meter.value u b) p x y)
    (d : 0≤Meter.count u b) : pin s n=(p ^^ test u b) := by
  have a := (h.write (k:=n) (by omega)).2.1
  rw [show decide (n=n+(Meter.count u b).toNat)=decide (Meter.count u b=0) by
    apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega] at a
  exact a

theorem linked (h : Rule30.Pulse.Blank z e) (l : 0≤e) (a : Bank.Boot z T L b)
    (d : 0≤Meter.count u b) (w : Row) (p x y : Bool) :
    Link (coupled z w e T u p x y) z w e T u b p x y := by
  have q : Stock.port T u.length≤e := by have := Stock.left T u.length;omega
  have g := Stock.clear h l T u
  obtain ⟨r,t⟩ := across a 128 u d
  have c := attached g q (Zero.pending t) r w p x y
  have v := Stock.linked h l a d w x y
  refine ⟨?_,?_,c,marked c d⟩
  · intro i o
    have f : 11≤-(Stock.shift (Stock.port T u.length) (Stock.start T u.length))+i := by
      have := Stock.left T u.length;unfold Stock.shift Stock.edge;omega
    rw [Stock.copy,Stock.home,view,coupled,distant _ _ _ f]
    exact v.keeps _ o
  intro j eq
  obtain ⟨u0,v0⟩ := v.ends j eq
  refine ⟨?_,?_⟩
  · intro i o
    rw [coupled,near _ _ _ (by omega) (by omega),u0 _ o]
  intro i o
  have g0 := Stock.bound q (Stock.start T u.length)
  rw [coupled,near _ _ _ (by omega) (by omega),v0 _ o]

theorem Link.write (h : Link s z w e T u b p x y) :
    let k := Stock.polls T u.length
    let r := exec (init p x y) k
    read (poll s k) (site k)=r.value ∧
    out s k=(r.value+if p ^^ test u b then (if r.dir then 1 else 3) else 0)%4 := by
  obtain ⟨r,_,t⟩ := h.run.write (k:=Stock.polls T u.length) (by omega)
  rw [h.enable] at t
  exact ⟨r,t⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
