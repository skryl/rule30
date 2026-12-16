import Rule30.CopperFlagSimulation

/-! A single initial site distinguishes the two generated tapes. One fixed
stationary detector is exact for the existence of 0110 anywhere on the
queue. Its opportunity is scheduled by n, and only this family is covered. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Loop (Setup)
open Queue.Binary (parse Move)
set_option maxRecDepth 4096
variable (n : Nat) (b : Bool)

theorem decision :
    let c := sender n b
    let t := span (setup n)
    let x := encoding.row (input n b)
    x (pin (setup n))=b ∧ c.tap (count n+1)+↑(travel n)=31 ∧
    run x t 31=b ∧
    (Reads c (c.row (epoch n)) ↔ b=false) ∧
    (detector.fires (run x (t+72)) ↔ b=false) ∧
    ∀ j<t+72, ¬detector.fires (run x j) := by
  dsimp only
  rw [installed]
  refine ⟨initial ..,address n b,received ..,(firstRead n b).2.2.2.1,?_,?_⟩
  · cases b
    · exact iff_of_true (ringing _).1 rfl
    exact iff_of_false (forever _ _) (by decide)
  cases b
  · exact (ringing _).2
  exact fun j _ => forever _ _

theorem exactSignal :
    let x := encoding.row (input n b)
    let s := CTS.initial program (input n b)
    (detector.eventually x ↔ Halts CTS.next detected s) ∧
    (detector.eventually x ↔ Halts CTS.next guarded s) ∧
    (detector.eventually x ↔ Halts CTS.next CTS.halted s) ∧
    (detector.eventually x ↔ b=false) := by
  have z := (simulation.correct (begins n b)).symm
  obtain ⟨s,d,t⟩ := outcome n b
  exact ⟨(z.trans t).trans d.symm,z,(z.trans t).trans s.symm,z.trans t⟩

theorem never (t : Nat) : ¬detector.fires (run (encoding.row (input n true)) t) := by
  rw [installed]
  exact forever _ _

theorem diagnostic :
    let y := switched (run (encoding.row (input n b)) (span (setup n)))
    (∀k w, ¬parse (sender n b) 18 (fun j => y (j+↑(travel n))) k (b::w)=true) ∧
    ∀j≤72, detector.fires (run y j) ↔ j=72 ∧ b=true := by
  dsimp only
  rw [installed]
  exact ⟨erased _ _,retrigger _ _⟩

theorem chronology :
    let first := stage n+3
    let read := count n
    let alarm := report (setup n)
    let drain := stop n+2
    read=first+1+7*n ∧
    time n false first<time n false read ∧
    time n false read+72=alarm ∧ alarm<time n false drain ∧
    ∀j<n, first<writeIndex n j ∧ writeIndex n j<read := by
  have u := increases n false (stage n+3) (count n) (by unfold count pass;omega)
    (fun j l => (clear _ _ _ l).1)
  refine ⟨by unfold count pass;omega,u,?_,markedBeforeDrain n,?_⟩
  · rw [contactTime];rfl
  exact fun j l => ⟨(everyCopy n j l).1,(everyCopy n j l).2.1⟩

end Rule30.Copper.Flag
