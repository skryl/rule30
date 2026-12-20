import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardTrial

/-!
Every safe signed tape, every positive scale, and every stationary
program. The sole edit is to the high-phase source pin. It gives
the full alternative controller input and silent prelude.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
open Zero (Pending)
open Ruler (frame)
open Bank (Mark)
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1450000
set_option maxRecDepth 4900

structure Impact (x y : Row) (w : ListOf) (b : Bool) (u : Nat) (p : Int) (r : Nat) : Prop where
  before : u≤r
  input : Rule30.run x u p=b
  sent : Contact.Landed x y (test w b) r
  causes : ∀d, trial x u p d p=d ∧ (∀i,i≠p → trial x u p d i=Rule30.run x u i) ∧
    Contact.Landed (trial x u p d) y (test w d) (r-u)

variable {x : Row} {z : Int} {u T L m : Nat} {b : Bool} {w : ListOf}

theorem ahead (T m n : Nat) :
    T+340≤epoch T m n ∧ site T m n+2*↑(T+340:Nat)≤0 := by
  unfold epoch beginAt Bank.beginAt elapsed site register Bank.register Bank.start Bank.port
    Bank.gap span
  omega

theorem cause (h : Mark x T u L z b) (d : Bool) (a : 0≤count w b) (q : 0≤count w d)
    (y : Row) (l : 0<m) :
    Contact.Landed (trial (scaled x y T w m) u (pin z u (bias T w.length m)) d)
      y (test w d) (date (epoch T m w.length)-u) := by
  have c : 12∣T := by have := h.boot.2.1;unfold Station.Beats at this;omega
  have f := ahead T m w.length
  obtain ⟨s,k,v,e,r⟩ := choose c f.1
  have g := h.early
  have p := h.place
  obtain ⟨j,t⟩ := across h.boot m w a
  have d0 := sentAt (m:=m) h q v r.aligned r.early
  have z0 := reroute r (Zero.pending t) j y (by omega) (by omega) d0
  have n : decide (m*(count w d).toNat=0)=decide (count w d=0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Nat.mul_eq_zero]
    omega
  rw [n] at z0
  exact z0

theorem impact (h : Mark x T u L z b) (a : ∀d,0≤count w d)
    (y : Row) (l : 0<m) :
    Impact (scaled x y T w m) y w b u (pin z u (bias T w.length m))
      (date (epoch T m w.length)) := by
  have f := ahead T m w.length
  have g := h.early
  have p := h.place
  refine ⟨by unfold date nominal;omega,?_,reached h.boot (a _) y l,?_⟩
  · have e := earlier x y T w m |>.front u (z+6) (by omega)
    rw [home,focus,view,frame,show -(bias T w.length m)+(z+6)+↑u=
        pin z u (bias T w.length m) by unfold pin;omega] at e
    exact e.trans h.raw
  intro d
  exact ⟨if_pos rfl,fun _ r=>if_neg r,cause h d (a _) (a _) y l⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard
