import Rule30.CompassQueueFlareReelFullPass

/-! The source language and a direct observer. The observer assembles each state from a prefix, suffix and ordered output labels without iterating the tag transition. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Drift.Scan (yes date)
open Spool (first_step first_zero second_step second_zero)
open Center (word_bit)
open Center.Reverse (word short)
set_option Elab.async false

def loop (m k : Nat) :=
  if k%2=0 then low (live m) else high (live m).tail

def unpack (v : Word) (j : Nat) :=
  if j≤v.length then patch false v j
  else if j≤countAt v then patch (odd v) (fresh v) (j-v.length)
  else if odd v then patch true (survivors v) (j-countAt v)
  else loop (tally v) (j-countAt v)

variable {v : Word} {i j k : Nat} {p : Bool}

theorem forever (h : running v) (k : Nat) :
    atStep v (countAt v+k)=loop (tally v) k := by
  have g : 0<tally v := List.count_pos_iff.mpr h.2
  obtain ⟨n,e⟩ : ∃n,tally v=n+1 := ⟨tally v-1,by omega⟩
  have a := survivors_eq h
  rw [atStep] at a
  rw [atStep,join,a,e,loop]
  split
  · rw [show k=2*(k/2) by omega,cycle]
  rw [show k=2*(k/2)+1 by omega,next,cycle,live]
  exact (first_zero _).2

theorem halt_fixed {x : Cfg} (h : CTS.halted x) (k : Nat) : move x k=x := by
  have g : CTS.next x=x := by
    rw [CTS.next]
    unfold CTS.halted at h
    rw [h]
  induction k with
  | zero => rfl
  | succ k ih => rw [next,ih,g]

theorem halts (v : Word) : Halts CTS.next CTS.halted (origin v) ↔ ¬running v := by
  constructor
  · rintro ⟨j,g⟩ h
    have a : CTS.halted (atStep v (countAt v+2*j)) := by
      change CTS.halted (move (origin v) j) at g
      rw [atStep,show countAt v+2*j=j+(countAt v+j) by omega,join,halt_fixed g]
      exact g
    have y : 0<tally v := List.count_pos_iff.mpr h.2
    obtain ⟨n,e⟩ : ∃n,tally v=n+1 := ⟨tally v-1,by omega⟩
    rw [forever h,loop,if_pos (by omega),e,live] at a
    cases a
  exact fun h => ⟨bound v,stops_early h⟩

theorem bound_time (a : liveAt v j) (h : ¬running v) : j≤bound v :=
  Nat.le_of_not_gt fun l => a _ l (stops_early h)

theorem display (a : liveAt v j) : atStep v j=unpack v j := by
  rw [unpack]
  split
  · exact inside false (by assumption)
  split
  · have g := first_pass v
    rw [atStep] at g
    rw [atStep,show j=v.length+(j-v.length) by omega,join,g,
      inside _ (by unfold countAt at *;omega),Nat.add_sub_cancel_left]
  by_cases e : running v
  · rw [if_neg (by simp [e.1])]
    exact (congrArg (atStep v) (show j=countAt v+(j-countAt v) by omega)).trans (forever e _)
  have g := bound_time a e
  have r : odd v=true := by
    by_cases u : odd v=false
    · have p : tally v=0 := List.count_eq_zero.mpr (fun b => e ⟨u,b⟩)
      rw [bound,survivors,written_length,List.length_replicate,p] at g
      omega
    simpa using u
  have t := second_pass v
  rw [atStep] at t
  rw [if_pos r,atStep,show j=countAt v+(j-countAt v) by omega,join,t,r,
    inside _ (by unfold bound at g;omega),Nat.add_sub_cancel_left]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Reel.Full
