import Rule30.DoubleRelayBobbinTrackLatchDuoTwinMount
import Rule30.DoubleRelayBobbinTrackLatchDuoShutterPlan

/-! Any two nonoverlapping command pairs. Three individual bits are
registered from the strict past. The fourth comes through the intact
beam. There is one initial installation and no reload at the retry. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false

variable (P v : Word) (i j : Nat)

def time := Shutter.time P v j
def approach := Shutter.approach P v j+8
def move := Shutter.move P v j+21
def ray (n : Nat) := East.site P v n 0+move P v j
def origin : Row := fun k => East.row P v (k-move P v j)
def former (x : Row) (n : Nat) := run x (East.tick P v n) (ray P v j n)
def plate (x : Row) := mount x (time P v j) (approach P v j)
    (former P v j x i) (former P v j x (i+14)) (former P v j x j)
def board := plate P v i j (origin P v j)

local notation "X" => board P v i j
local notation "A" => approach P v j
local notation "T" => time P v j

theorem aligned : Aligned T A := by
  have h := Shutter.aligned P v j
  unfold Shutter.Aligned at h
  unfold time approach Aligned
  omega

theorem lane : ray P v j (j+14)=A+13 := by
  have h := Shutter.lane P v j
  unfold Shutter.ray at h
  unfold ray move approach
  omega

theorem entry : A+13-↑T=(East.gate P v).tap (3*(j+14)+1)+move P v j := by
  have h := Shutter.entry P v j
  unfold time approach move
  omega

theorem kept (s : Nat) (k : Int) (l : (East.gate P v).tap (3*(j+14)+1)+↑s≤k) :
    run X s (k+move P v j)=run (East.row P v) s k := by
  rw [board,plate,keep _ _ _ _ _ _ _ _ (by rw [entry];omega)]
  unfold origin
  simp only [Int.sub_eq_add_neg,TrackOrigin.shifted,Int.add_neg_cancel_right]

theorem preserved (n : Nat) (l : n≤j+14) :
    former P v j X n=samples P v true n := by
  rw [former,ray,kept]
  · simpa only [East.date,East.delay,Nat.mul_zero,Nat.add_zero] using East.copy P v n 0
  rw [East.site,East.date,East.delay,Nat.mul_zero,Nat.add_zero]
  rcases Nat.lt_or_eq_of_le l with u|rfl
  · have a := (East.gate P v).decreasing (show 3*n+1<3*(j+14)+1 by omega)
    omega
  omega

theorem literal (k : Int) (l : 0≤k) :
    X (k+move P v j)=East.row P v k := by
  have a := East.radius P v (j+14)
  exact kept P v i j 0 k (by rw [East.tap];omega)

theorem input_bit (n : Nat) : former P v j (origin P v j) n=samples P v true n := by
  rw [former,ray]
  unfold origin
  simp only [Int.sub_eq_add_neg,TrackOrigin.shifted,Int.add_neg_cancel_right]
  simpa only [East.date,East.delay,Nat.mul_zero,Nat.add_zero] using East.copy P v n 0

variable {P v} {H : Prop} (h : Emitter P v H)
include h

theorem earlier (n : Nat) (l : n<j+14) : East.tick P v n<time P v j :=
  East.rising h l

theorem strict {x y : Row} (u : i+14<j)
    (q : Beam.past x (time P v j) (approach P v j+13)=Beam.past y (time P v j) (approach P v j+13))
    (e : ∀n,n=i ∨ n=i+14 ∨ n=j → ∀s<time P v j,
      run x s (ray P v j n)=run y s (ray P v j n))
    (k : Int) (l : k<approach P v j+13-↑(time P v j)) :
    plate P v i j x k=plate P v i j y k := by
  have g (n : Nat) (v1 : n=i ∨ n=i+14 ∨ n=j) :
      former P v j x n=former P v j y n := e n v1 _ (earlier j h n (by omega))
  rw [plate,plate,g i (.inl rfl),g (i+14) (.inr (.inl rfl)),g j (.inr (.inr rfl)),
    common _ _ _ _ _ _ q _ l]

theorem input :
    Quiet.Beam (origin P v j) (time P v j) (approach P v j+13)
      (samples P v true (j+14)) (3*(j+14)+3) := by
  have g := East.corridor h (j+14) 0
  simp only [East.date,East.delay,Nat.mul_zero,Nat.add_zero] at g
  have r := lane P v j
  unfold ray at r
  unfold Quiet.Beam origin time Shutter.time
  simp only [Int.sub_eq_add_neg,TrackOrigin.shifted]
  refine ⟨?_,fun k l m=>?_⟩
  · rw [show approach P v j+13+ -move P v j=East.site P v (j+14) 0 by omega]
    exact g.1
  apply g.2 <;> omega

theorem contact :
    Loaded (run (board P v i j) (time P v j)) (approach P v j)
      (samples P v true i) (samples P v true (i+14))
      (samples P v true j) (samples P v true (j+14)) := by
  rw [board,plate,input_bit,input_bit,input_bit]
  exact loaded _ _ _ (input j h) (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
