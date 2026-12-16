import Rule30.TrackChimeFanInAlarm

namespace Rule30.TrackChime.FanIn
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Weave (Machine State)
open Rally (U bank S Room encode output sel train spread retries)

/-! Despite the simple independent encoding there are pairs
of opposite answers with arbitrarily long common local histories. -/

open Steer.Motor.Signal (heard)
def last (n : Nat) := Z n ++ [true]

theorem last_length (n : Nat) : (last n).length=n+1 := by
  rw [last,List.length_append,Z_length];rfl

theorem position (n : Nat) :
    Rally.signal (retries (last n))=true ∧ Rally.skips (retries (last n))=n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show last (n+1)=false::last n by rw [last,last,Z,Z,List.replicate_succ,List.cons_append],
      retries,List.map_cons,←retries,Rally.signal,Rally.skips,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem stand {x : Row} (n : Nat) (j : Int) (h : Rally.At x j (retries (Z n))) :
    Rally.At x (j+548*↑n) [] := by
  induction n generalizing j with
  | zero => rw [Int.natCast_zero,Int.mul_zero,Int.add_zero];exact h
  | succ n ih =>
    rw [show (Z (n+1))=false::Z n by rw [Z,Z,List.replicate_succ],
      retries,List.map_cons,←retries] at h
    rw [show j+548*↑(n+1:Nat)=j+548+548*↑n by omega]
    exact ih _ h.skip

theorem common_history (n m r : Nat) (h : Size (n+1) m r) :
    heard (install m r (last n)) ∧ ¬heard (install m r (Z (n+1))) ∧
      ∀t : Nat,∀i : Int,i+↑t<101+548*↑n →
        run (install m r (last n)) t i=run (install m r (Z (n+1))) t i := by
  have f := setup m r (last n) (by rw [last_length];exact h)
  have g := setup m r (Z (n+1)) (by rw [Z_length];exact h)
  have v := f.first (position n).1
  rw [(position n).2] at v
  have z := stand _ _ g
  refine ⟨(Rally.alarm f).mpr (position n).1,?_,?_⟩
  · rw [alarm _ _ _ (by rw [Z_length];exact h),none];decide
  intro t i p
  apply light_cone
  intro j _ q
  rw [v.2 _ (by omega),z.below _ (by omega)]

end Rule30.TrackChime.FanIn
