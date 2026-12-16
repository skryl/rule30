import Rule30.CopperGuardRetryMove

/-!
At the opportunity the live train issues a literal low. Its
competitor gave a literal high at that command, earlier. At the
nominal date no command is issued on that branch, but the same
physical ray is high again. Its value is guaranteed by calibration.
-/
namespace Rule30.Copper.GuardRetry
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

open GuardFork (Socket)
open Queue.Binary (parse)

variable (n : Nat)

theorem lateAge : age 0 (input false)+(socket n).elapsed=
    age (count n) (Siren.flag++payload n) := by
  rw [←sync,absolute,low]

theorem shifted : age 0 (input true)+(socket n).elapsed=
    delta+age (count n) (Siren.flag++payload n) := by
  rw [gap,←lateAge];omega

theorem idle (i : Nat) : tick n true i≠(socket n).tick := by
  intro g
  by_cases l : i<count n
  · exact (Nat.ne_of_lt (Nat.lt_trans (earlier n true l) (quietEarlier n))) g
  have z : stamp true i=(socket n).elapsed :=
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (socket n).power) g
  have u := absolute true i
  rw [z,shifted] at u
  have f (j : Nat) (h : count n≤j) (w : Word) : 2^14∣age j w :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 14≤j by unfold count at h;omega))
      (Queue.Binary.aligned _ _)
  have v := f _ (Nat.le_refl _) (Siren.flag++payload n)
  have e := f i (by omega) (current true i).tape
  unfold delta at u
  omega

theorem ready (b : Bool) :
    (board n b).row (stamp b (count n)) ((socket n).ray)=b := by
  cases b
  · exact normal n false _ (true::true::false::payload n) (low n)
  exact normal n true _ [false,false,false] (high n)

theorem value (b : Bool) :
    (board n b).row (socket n).elapsed ((socket n).ray)=b := by
  cases b
  · rw [←sync];exact ready _ _
  have e := view n (input true) (count n+1) (socket n).elapsed (Nat.le_refl _)
  rw [tap _ _ _ (Nat.le_refl _),entry,Nat.add_assoc,shifted,←Nat.add_assoc,
    show bias n=phase (clock n) (count n) from rfl] at e
  exact e.trans (standby _ _ (by unfold count;omega) (true::true::false::payload n))

theorem latch (b : Bool) :
    run (seed n (input b)) (socket n).tick ((socket n).port+31)=b := by
  rw [←(socket n).position]
  exact value n b

theorem sameWest (i : Int) (h : i<(socket n).port+31) :
    run (seed n (input false)) (socket n).tick i=
      run (seed n (input true)) (socket n).tick i := by
  let j := i-↑(socket n).tick
  have a : j<(socket n).ray := by have := (socket n).position;unfold j;omega
  have e (b : Bool) : run (seed n (input b)) (socket n).tick i=
      Ruler.frame (seed n (input b)) (socket n).tick j := by
    rw [Ruler.frame,show j+↑(socket n).tick=i by unfold j;omega]
  rw [e,e,seed,seed]
  exact (Copper.lower _ _ _ _ _ a).trans (Copper.lower _ _ _ _ _ a).symm

end Rule30.Copper.GuardRetry
