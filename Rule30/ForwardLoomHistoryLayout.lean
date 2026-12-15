import Rule30.ForwardLoomHistoryRead

/-! The same length-only timing with a modified shared spacing
and equal padding on both arms. -/
namespace Rule30.SparseTag.History
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open ForwardLoom.Duel (Layout Enough)
open ForwardLoom.History (tag index)
open Focus.Path (seed)
open Duel (raw)
open Sync (template ticks wait reserve)

def bias (N : Nat) := 36+143*Sync.distance N 0+(seed program).distance (Duel.address N+1)
def position (N m : Nat) := index N (bias N) m
def key (N m : Nat) := tag N (bias N) m
def setup (N m n : Nat) := Sync.layout N (position N m) (position N n)
def plan (m n : Nat) := setup (Duel.size m n) m n
def code := Sync.compile (fun w => setup w.length (Duel.leftCount w) (Duel.rightCount w))
  fun w => template w.length (Duel.flag w)
def start (m n : Nat) (b : Bool) := code.row (raw m n b)

variable (m n : Nat) (b : Bool)

theorem installed : start m n b=(plan m n).start (template (Duel.size m n) b) := by
  rw [start,code,Sync.compiled]
  simp only [Duel.length,Duel.leftValue,Duel.rightValue,Duel.flagValue]
  rfl

theorem enough : Enough (plan m n).east (plan m n).ticks := by
  change 32*ticks (Duel.size m n)≤143*Sync.distance (Duel.size m n) (position (Duel.size m n) m)
  have a := Sync.limit (Duel.size m n)
  unfold Sync.distance
  omega

theorem aligned : (plan m n).Aligned b (template (Duel.size m n) b) :=
  by
    refine ⟨wait (Duel.size m n),?_⟩
    unfold template
    apply Nat.sub_add_cancel
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (Nat.le_add_left ..)

theorem calibration {k : Nat} (h : k≤Duel.address (Duel.size m n)) :
    2^k ∣ (seed program).P*template (Duel.size m n) b+(plan m n).ticks := by
  obtain ⟨r,g⟩ := aligned m n b
  rw [Layout.ticks,←Nat.mul_add,g]
  apply Nat.dvd_mul_left_of_dvd
  apply Nat.dvd_add
  · exact Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Rotor.Front.Pair.Compass.Queue.aligned ..)
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (Nat.le_trans h (Nat.le_add_right ..))) _

theorem offset : (plan m n).offset=↑(plan m n).ticks-↑(key (Duel.size m n) m) := by
  rw [Layout.offset,ForwardLoom.Duel.shift,ForwardLoom.Duel.origin,
    ForwardLoom.Duel.location,Clock.tap,show (seed program).d=0 from rfl]
  rw [show (plan m n).address=Duel.address (Duel.size m n) from rfl,
      show (plan m n).east=Sync.distance (Duel.size m n) (position (Duel.size m n) m) from rfl]
  dsimp only [key,tag,bias,position,Sync.distance]
  omega

end Rule30.SparseTag.History
