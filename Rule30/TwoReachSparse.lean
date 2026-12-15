import Rule30.TwoReachDwellCount
import Rule30.TwoReachLatchOrbit
import Rule30.TwoFiveLatchRotation

/-!
Only the possible first halts on the actual two operands are tested.
The filter uses no program bits. Each remaining clause runs on live
instruction flags and thresholds. A five-turn rotation completes each
stage, even if its candidate set is empty.
-/
namespace Rule30.Two.Reach.Fast.Sparse
open Ray (Table State Label)
open Paths (Path)
open Feedback.Five (Device)
open Feedback.Five.Latch Feedback.Five.Latch.Once
open First.Resident (enabled)
variable {m : Nat}

def candidates (s : State m) (h : Nat) :=
  (First.batch s.pc h).filter (enabled s m s.pc)

def pins (s : State m) (h : Nat) := (candidates s h).flatMap (Stream.path s.pc)

def queries (p : Table m) (s : State m) (h : Nat) :=
  (pins s h).map (Stream.Pin.resolve (Paths.read p s.x s.y))

def phase (p : Table m) (s : State m) (h : Nat) :=
  (tape (queries p s h)).seq delay

def guide (p : Table m) (s : State m) : Nat → Device
  | 0 => Device.skip
  | h+1 => (guide p s h).seq (phase p s h)

def turns (s : State m) : Nat → Nat
  | 0 => 0
  | h+1 => turns s h+(2*(pins s h).length+5)

def tick (s : State m) (h : Nat) := 13*turns s h

variable (p : Table m) (s : State m)

theorem tracks (h : Nat) : Tracks (guide p s h) := by
  induction h with
  | zero => exact Once.skip
  | succ h ih => exact ih.join ((Once.tests _).join Once.wait)

theorem duration (h : Nat) : (guide p s h).cost=turns s h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [guide,Device.cost_seq,ih,phase,Device.cost_seq,cost,queries,List.length_map,
      turns]
    rfl

theorem grows (h : Nat) : turns s h+5≤turns s (h+1) := by rw [turns];omega

theorem early (h : Nat) : 5*h≤turns s h := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih => have := grows s h;omega

theorem correct (h : Nat) :
    (candidates s h).any (Paths.valid p s)=(First.batch s.pc h).any (First.verdict p s) := by
  rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨w,a,b⟩
    have g := (List.mem_filter.mp a).1
    exact ⟨_,g,by rw [First.verdict,(First.member g).2.2,Bool.true_and,b]⟩
  rintro ⟨w,a,b⟩
  have k := ((Bool.and_eq_true _ _).mp b).2
  have v := k
  rw [Paths.valid,Paths.check,Pool.split_tests,Bool.and_eq_true,Bool.and_eq_true] at v
  exact ⟨w,List.mem_filter.mpr ⟨a,by simp [enabled,v.1.2,v.2]⟩,k⟩

theorem next (h : Nat) (won : Bool) :
    (phase p s h).action (level won true)=
      level (won || (First.batch s.pc h).any (First.verdict p s)) true := by
  rw [phase,Device.apply_seq,back,← correct]
  exact Stream.many p s (candidates s h) won

theorem result (h : Nat) :
    (guide p s (h+1)).action 4=
      level ((First.through s.pc h).any (First.verdict p s)) true := by
  induction h with
  | zero =>
    rw [guide,Device.apply_seq,First.through]
    exact next p s 0 false
  | succ h ih =>
    rw [guide,Device.apply_seq,ih,next,First.through,List.any_append]

theorem won (h : Nat) :
    (guide p s (h+1)).action 4=0 ↔
      ∃ i, i≤h ∧ stopped p (iterateSource (step p) s i) := by
  rw [result,← First.through_eval]
  cases (First.through s.pc h).any (First.verdict p s) <;> decide

end Rule30.Two.Reach.Fast.Sparse
