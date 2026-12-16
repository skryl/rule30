import Rule30.CopperLoopSimulation

/-! An unbounded number of writes before a generated read with a
physical packet or permanent silence. Input length still fixes the
contact opportunity in advance. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Queue.Binary (State parse Move)

variable (n : Nat) (b : Bool)

theorem dateFormula : date (setup n)=2^(2*count n-1)+1 := by
  rw [date,formula,show (8:Nat)=2^3 from rfl,←Nat.pow_add,←Nat.pow_add]
  rw [show count n+(3+2*writes n)=2*count n-1 by unfold count;omega]

theorem unbounded : n<writes n ∧ n<count n ∧ n<date (setup n) := by
  rw [dateFormula]
  have z : 2*count n-1<2^(2*count n-1) := Nat.lt_two_pow_self
  unfold count writes at *
  omega

theorem contact :
    let c := sender n b
    let t := date (setup n)
    let x := encoding.row (input n b)
    c.tap (count n+1)+↑t=31 ∧ run x t 31=b ∧
    (Reads c (c.row (epoch n)) ↔ b=false) ∧
    (detector.fires (run x (t+72)) ↔ b=false) ∧
    ∀ j<t+72, ¬detector.fires (run x j) := by
  dsimp only
  rw [installed]
  refine ⟨(location n b).1,reading _ _,?_,?_,?_⟩
  · cases b
    · exact iff_of_true (firstRead n).2.2.2.1 rfl
    exact iff_of_false (rawMiss n).2.1 (by decide)
  · cases b
    · exact iff_of_true (ringing (setup n)).1 rfl
    exact iff_of_false (forever _ _) (by decide)
  cases b
  · exact (ringing (setup n)).2
  exact fun t _ => forever _ t

theorem exactSignal :
    let x := encoding.row (input n b)
    (detector.eventually x ↔ Halts CTS.next guarded (first (input n b))) ∧
    (detector.eventually x ↔ Halts CTS.next CTS.halted (first (input n b))) ∧
    (detector.eventually x ↔ b=false) := by
  have z := (simulation.correct (begins n b)).symm
  obtain ⟨s,t⟩ := outcome n b
  exact ⟨z,(z.trans t).trans s.symm,z.trans t⟩

theorem never (t : Nat) :
    ¬detector.fires (run (encoding.row (input n true)) t) := by
  rw [installed]
  exact forever _ _

theorem diagnostic :
    let t := date (setup n)
    let y := edited (run (encoding.row (input n false)) t)
    ¬Reads (sender n false) (fun j => y (j+↑t)) ∧
    ∀u≤268, ¬detector.fires (run y u) := by
  dsimp only
  rw [installed]
  refine ⟨?_,vetoed (setup n)⟩
  rintro ⟨k,w,_,r⟩
  exact erased n k _ r

end Rule30.Copper.Loop
