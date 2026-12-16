import Rule30.CopperEqualSimulation

/-! Equal-length competitors. A single input bit changes the first
conditional write and the later generated read. The opportunity
is still at a command index predictable from input length. -/
namespace Rule30.Copper.Equal
open Rotor.Front.Pair.Compass

open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Loop (Setup)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open QueueVeto.Generated (detector)
open Loop (token pairs writes abundant snoc sizePairs flag)
open Pad (program first second)
open Queue.Binary (State parse Move)

variable (n : Nat) (b : Bool)

theorem unbounded : n<writes n ∧ n<count n ∧ n<date (setup n) := by
  have t := dateFormula n
  have z : 2*count n<2^(2*count n) := Nat.lt_two_pow_self
  unfold count writes at *
  omega

theorem normalized (q : Setup) (v : Bool) : run (start q v) (date q+1) 31=v := by
  rw [full]
  cases v with
  | false => rw [atRank q 31 (by decide),Loop.polarity]
  | true => rw [idle,restored,high]

theorem decision :
    let c := sender n b
    let t := date (setup n)
    let x := encoding.row (input n b)
    x (c.tap (count n+1))=b ∧ c.tap (count n+1)+↑t=30 ∧
    run x t 30=(b ^^ Loop.direct (count n)) ∧ run x (t+1) 31=b ∧
    (Reads c (c.row (epoch n)) ↔ b=false) ∧
    (detector.fires (run x (t+73)) ↔ b=false) ∧
    ∀ j<t+73, ¬detector.fires (run x j) := by
  dsimp only
  rw [installed]
  have g := tapValue n b
  refine ⟨g.2.1,g.1,signal _ _,normalized _ _,?_,?_,?_⟩
  · cases b
    · exact iff_of_true (firstRead n).2.2.2.1 rfl
    exact iff_of_false (rawMiss n).1 (by decide)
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
    let y := switched (run (encoding.row (input n false)) t)
    ¬Reads (sender n false) (fun j => y (j+↑t)) ∧
    ∀u≤269, ¬detector.fires (run y u) := by
  dsimp only
  rw [installed]
  refine ⟨?_,vetoed (setup n)⟩
  rintro ⟨k,w,_,r⟩
  exact erased n k _ r

end Rule30.Copper.Equal
