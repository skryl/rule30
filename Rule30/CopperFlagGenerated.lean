import Rule30.CopperFlagSteps

/-! On the short tape, 0110 is written and then every generated cell
is copied once more. Both branches meet at the same command. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat) (b : Bool)

theorem written : current n b (stage n)=cfg 4 (extension n b++made n) := by
  rw [current,state,stage,plus,plus]
  change iterateSource CTS.next (iterateSource CTS.next
    (iterateSource CTS.next (cfg 0 (input n b)) 14) (7*n)) 4=_
  rw [input,stem,List.append_assoc,List.append_assoc,booted,
    List.append_assoc,consume _ _ _ newCell,List.append_assoc,List.append_assoc,padded,
    made,data]

theorem writeFlag :
    current n false (stage n+3)=cfg 0 (false::(data n++mark)) := by
  rw [current,state,plus]
  change iterateSource CTS.next (current n false (stage n)) 3=_
  rw [written,show extension n false=[] from rfl,List.nil_append,made,madeMark]

theorem rewrite :
    current n false (stage n+4)=cfg 1 (data n++mark) := by
  rw [current,state,plus]
  change iterateSource CTS.next (current n false (stage n)) 4=_
  rw [written,show extension n false=[] from rfl,List.nil_append,made,replace]

theorem generated : current n b (count n)=cfg 1 (produced n b) := by
  rw [count,pass,←Nat.add_assoc,current,state,plus]
  change iterateSource CTS.next (current n b (stage n+4)) _=_
  cases b with
  | false =>
    rw [rewrite,data,consume _ _ _ copied]
    rfl
  | true =>
    rw [current,state,plus]
    change iterateSource CTS.next (iterateSource CTS.next (current n true (stage n)) 4) _=_
    rw [written,show extension n true=jump++rep blank n from rfl,
      List.append_assoc,extensionStep,consume 1 blank [] (by simpa using skipped),erasedRep,List.append_nil]
    rfl

def finalWord (b : Bool) := if b then carrier else [true]

theorem last : current n b (stop n)=cfg 5 (finalWord b) := by
  rw [stop,current,state,plus]
  change iterateSource CTS.next (current n b (count n)) _=_
  rw [generated,pass,plus]
  have h : iterateSource CTS.next (cfg 1 (produced n b)) 4=cfg 5 (data n++finalWord b) := by
    cases b
    · exact readMark _
    exact readLead _
  rw [h,data,consume 5 cell [] (by simpa using removed),erasedRep,List.append_nil]

theorem empty : current n false (stop n+2)=cfg 0 [] := by
  rw [current,state,plus]
  change iterateSource CTS.next (current n false (stop n)) 2=_
  rw [last]
  rfl

theorem recycle (j : Nat) :
    current n true (stop n+7*j)=cfg 5 carrier := by
  induction j with
  | zero => exact last n true
  | succ j ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,current,state,plus]
    change iterateSource CTS.next (current n true (stop n+7*j)) 7=_
    rw [ih,repeatCarrier]

end Rule30.Copper.Flag
