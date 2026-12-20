import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadBeam
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestImpact

/-! One isolated mark substitution before the infinite program starts. -/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Rule30.Transit.West
open Ruler (frame)
open Zero (Pending)
open Bank (Mark)
set_option maxRecDepth 7400
set_option maxHeartbeats 3200000
set_option Elab.async false

variable {x : Row} {j z : Int} {t u n T L m : Nat} {v b d : Bool}

theorem revise (h : Pending x j (t+wait n v) true) (a : 12∣t)
    (g : u≤T) (l : T≤t) (k : 12∣T) (r : j+2*↑(T-u:Nat)≤z+6)
    (w : Load) (d : Bool) :
    Guard.changed (prewire x j t w) u z d T=
      Port.mount (Guard.changed x u z d T) (place j w) j (t-T) := by
  have f := Guard.trimmed h a k l (place j w)
  have q : Agree (prewire x j t w) x (j-24) := fun _ _=>if_neg (by omega)
  funext i
  by_cases e : j-24≤i
  · rw [Guard.same q _ _ _ _ _ e,Port.mount,Drive.board,if_neg (by omega)]
  rw [Guard.lower _ g z d r i (by omega),prewire,f,Port.mount,Port.mount,Drive.board,
    Drive.board,if_pos (by omega),if_pos (by omega)]

theorem convert (h : Pending x j (t+wait n v) true) (a : 12∣t)
    (g : u≤T) (l : T≤t) (k : 12∣T) (r : j+2*↑(T-u:Nat)≤z+6)
    (p : Pending (Guard.changed x u z d T) j (t-T+wait m b) true) (f0 : (decide (m=0) && !b)=(!d))
    (w : Load) :
    Placed (trial (release x j t w) u (Guard.pin z u (center j (t+144))) d (t+144))
      w.pulses ⟨w.lo,!d⟩ := by
  let y := Port.mount (Guard.changed x u z d T) (place j w) j (t-T)
  have e : trial (release x j t w) u (Guard.pin z u (center j (t+144))) d (t+144)=
      view (frame y (t-T+144)) (j-209) := by
    funext i
    rw [trial,release,view,Guard.branch,Nat.add_sub_of_le (show u≤t+144 by omega),
      view,view]
    have q : Guard.changed (prewire x j t w) u z d (t+144)=frame y (t-T+144) := by
      unfold y
      rw [←revise h a g l k r w d,Guard.changed,Guard.changed,←Ruler.add,
        show T-u+(t-T+144)=t+144-u by omega]
    rw [q,center,show j-209+2*↑(t+144:Nat)-↑(t+144:Nat)+(-↑(t+144:Nat)+i)=
      j-209+i by omega]
  obtain ⟨c,f⟩ := Port.release p (by omega) (place j w)
  have p0 : (∀i,i<j-193 → frame y (t-T+144) i=place j w i) := c
  have p1 : frame y (t-T+144) (j-193)=(decide (m=0) && !b) := f
  rw [e]
  exact inlet p0 (p1.trans f0)

theorem changed (h : Mark x T t L z b) (d : Bool) (l : 0<m) (w : Load) :
    Placed (trial (beam x T m w) t
      (Guard.pin z t (offset T m)) d (issue T m)) w.pulses ⟨w.lo,!d⟩ := by
  obtain ⟨a,q⟩ := across h.boot m Guard.sense (Guard.logic.1 _)
  have k : 12∣T := by have := h.boot.2.1;unfold Station.Beats at this;omega
  have f := Guard.ahead T m Guard.sense.length
  have p := Guard.sentAt (m:=m) h (Guard.logic.1 d) (Nat.le_refl T) k (by omega)
  exact convert (Zero.pending q) a h.early (by omega) k
    (z:=z) (by have := h.place;omega) p (sign d l) w

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
