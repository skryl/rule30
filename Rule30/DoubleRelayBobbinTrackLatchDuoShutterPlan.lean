import Rule30.DoubleRelayBobbinTrackLatchDuoShutterMount
import Rule30.DoubleRelayBobbinTrackLatchDuoEastBeam

/-! Both samples of the fourteen-command test occur on the mounted
orbit. The first is used in preparing the permit. Only the second
is admitted directly through the preserved half-line at contact. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

def location (t : Nat) : Int := 1820*↑t + 2364
def receipt (t : Nat) := 3641*t+4725

theorem coordinates (t : Nat) :
    Aligned t (location t) ∧ due t (location t)=receipt t ∧ receipt t%35=t%35 := by
  unfold Aligned due location receipt
  omega

variable (P v : Word) (i : Nat)
def time := East.tick P v (i+14)
def approach := location (time P v i)
def move := approach P v i-East.site P v (i+14) 0
def ray (j : Nat) := East.site P v j 0+move P v i
def origin : Row := fun j=>East.row P v (j-move P v i)
def prior (x : Row) := run x (East.tick P v i) (ray P v i i)

def plate (x : Row) := mount x (time P v i) (approach P v i) (prior P v i x)
def board := plate P v i (origin P v i)
def output := receipt (time P v i)

theorem aligned : Aligned (time P v i) (approach P v i) := (coordinates _).1

theorem end_time : due (time P v i) (approach P v i)=output P v i :=
  (coordinates _).2.1

theorem lane : ray P v i (i+14)=approach P v i := by
  unfold ray move;omega

theorem entry :
    approach P v i-↑(time P v i)=(East.gate P v).tap (3*(i+14)+1)+move P v i := by
  have y := lane P v i
  simp only [ray,East.site,East.date,East.delay,Nat.mul_zero,Nat.add_zero] at y
  unfold time;omega

theorem kept (s : Nat) (j : Int) (l : (East.gate P v).tap (3*(i+14)+1)+↑s≤j) :
    run (board P v i) s (j+move P v i)=run (East.row P v) s j := by
  rw [board,plate,keep _ _ _ _ _ _ (by rw [entry];omega)]
  unfold origin
  simp only [Int.sub_eq_add_neg,TrackOrigin.shifted,Int.add_neg_cancel_right]

theorem preserved (j : Nat) (l : j≤i+14) :
    run (board P v i) (East.tick P v j) (ray P v i j)=samples P v true j := by
  rw [ray,kept]
  · simpa only [East.date,East.delay,Nat.mul_zero,Nat.add_zero] using East.copy P v j 0
  rw [East.site,East.date,East.delay,Nat.mul_zero,Nat.add_zero]
  rcases Nat.lt_or_eq_of_le l with u|rfl
  · have a := (East.gate P v).decreasing (show 3*j+1<3*(i+14)+1 by omega)
    omega
  omega

theorem literal (j : Int) (l : 0≤j) :
    board P v i (j+move P v i)=East.row P v j := by
  have a := East.radius P v (i+14)
  exact kept P v i 0 j (by rw [East.tap];omega)

theorem approval : prior P v i (origin P v i)=samples P v true i := by
  rw [prior,ray]
  unfold origin
  simp only [Int.sub_eq_add_neg,TrackOrigin.shifted,Int.add_neg_cancel_right]
  simpa only [East.date,East.delay,Nat.mul_zero,Nat.add_zero] using East.copy P v i 0

theorem readback : prior P v i (board P v i)=prior P v i (origin P v i) :=
  (preserved P v i i (by omega)).trans (approval P v i).symm

variable {P v} {H : Prop} (h : Emitter P v H)
include h

theorem earlier : East.tick P v i<time P v i :=
  East.rising h (show i<i+14 by omega)

theorem strict {x y : Row}
    (q : Beam.past x (time P v i) (approach P v i)=Beam.past y (time P v i) (approach P v i))
    (e : ∀s<time P v i,run x s (ray P v i i)=run y s (ray P v i i))
    (j : Int) (l : j<approach P v i-↑(time P v i)) :
    plate P v i x j=plate P v i y j := by
  have a : prior P v i x=prior P v i y := e _ (earlier i h)
  rw [plate,plate,a,common _ _ _ _ q _ l]

theorem input :
    Quiet.Beam (origin P v i) (time P v i) (approach P v i)
      (samples P v true (i+14)) (3*(i+14)+3) := by
  have g := East.corridor h (i+14) 0
  simp only [East.date,East.delay,Nat.mul_zero,Nat.add_zero] at g
  unfold Quiet.Beam origin time
  simp only [Int.sub_eq_add_neg,TrackOrigin.shifted]
  refine ⟨?_,fun j l m=>?_⟩
  · rw [show approach P v i+ -move P v i=East.site P v (i+14) 0 by unfold move;omega]
    exact g.1
  apply g.2 <;> unfold move <;> omega

theorem contact :
    Pin (run (board P v i) (time P v i)) (approach P v i)
      (samples P v true i) (samples P v true (i+14)) := by
  rw [board,plate,approval]
  exact loaded _ (input i h) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Shutter
