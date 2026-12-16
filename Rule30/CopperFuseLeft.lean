import Rule30.CopperFuseQuiet

/-! The other prefix produces its first 0110 at command 63. On either
branch the two generated head symbols decide its presence at K. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
open Flag (scan scanned)
open Flag.State

def earlyOutput (i : Nat) := (script 0 ((initial false).take i)).2

variable (n : Nat) (a : Bool)

theorem stampLeft (i : Nat) (l : i≤70) :
    (current n a false i).tape=(input n a false).drop i++earlyOutput i := by
  let w := input n a false
  have z : w.take i=(initial false).take i := by
    rw [show w=initial false++(rep emit n++(pad++extension n a)) by
      simp [w,input,stem,List.append_assoc],List.take_append_of_le_length (by rw [sizeInitial];exact l)]
  have e := process 0 (w.take i) (w.drop i)
  have g : i≤w.length := by unfold w;rw [lengthInput,stage];omega
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left g,z] at e
  exact congrArg CTS.Config.tape e

set_option maxRecDepth 3000 in
theorem earlyClean : scan one (earlyOutput 62)≠bad := by decide +kernel

set_option maxRecDepth 3000 in
theorem earlyMark : earlyOutput 63=(leftWord true).take 14++mark := by decide +kernel

theorem newLeft :
    detected (current n a false 63) ∧ ∀i<63,¬detected (current n a false i) := by
  constructor
  · refine ⟨(input n a false).drop 63++(leftWord true).take 14,[],?_⟩
    rw [stampLeft _ _ _ (by decide),earlyMark,List.append_nil,List.append_assoc]
  intro i l
  have p : 62≤(input n a false).length := by rw [lengthInput,stage];omega
  apply Flag.noCopy (CTS.initial program (input n a false)) 62 p
    (earlyOutput 62) (stampLeft n a 62 (by decide)) _ i (by omega)
  change scan init (input n a false++earlyOutput 62)≠bad
  rw [scanned,inputClean];exact earlyClean

theorem marked (b : Bool) : detected (current n a b (count n)) ↔ active a b := by
  cases b with
  | false =>
    have u : carries (payload n a false) := by
      refine ⟨(leftWord a).take 14,data n,?_⟩
      rfl
    rw [generated]
    exact iff_of_true u (by simp [active])
  | true =>
    cases a
    · rw [generated]
      exact iff_of_true (Flag.atFront ⟨_,rfl⟩) rfl
    exact iff_of_false (continuing _ _).2 (by simp [active])

end Rule30.Copper.Fuse
