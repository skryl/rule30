import Rule30.CopperFlagCode

/-! Behavior of each finite block with any following tape. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

theorem booted (w : Word) :
    iterateSource CTS.next (cfg 0 (boot++w)) 14=cfg 0 (w++lead) := by
  simp [boot,blank,lead,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem newCell (w : Word) :
    iterateSource CTS.next (cfg 0 (emit++w)) 7=cfg 0 (w++cell) := by
  simp [emit,cell,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem padded (w : Word) :
    iterateSource CTS.next (cfg 0 (pad++w)) 4=cfg 4 w := by
  simp [pad,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem copied (w : Word) :
    iterateSource CTS.next (cfg 1 (cell++w)) 7=cfg 1 (w++cell) := by
  simp [cell,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem skipped (w : Word) :
    iterateSource CTS.next (cfg 1 (blank++w)) 7=cfg 1 w := by
  simp [blank,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem removed (w : Word) :
    iterateSource CTS.next (cfg 5 (cell++w)) 7=cfg 5 w := by
  simp [cell,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem firstWrite (w : Word) :
    iterateSource CTS.next (cfg 4 (lead++w)) 2=cfg 6 ([true,false]++w++[false]) := by
  simp [lead,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem madeMark (w : Word) :
    iterateSource CTS.next (cfg 4 (lead++w)) 3=cfg 0 (false::(w++mark)) := by
  simp [lead,mark,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem replace (w : Word) :
    iterateSource CTS.next (cfg 4 (lead++w)) 4=cfg 1 (w++mark) := by
  simp [lead,mark,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem extensionStep (w : Word) :
    iterateSource CTS.next (cfg 4 (jump++w)) 4=cfg 1 w := by
  simp [jump,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem readMark (w : Word) :
    iterateSource CTS.next (cfg 1 (mark++w)) 4=cfg 5 (w++[true]) := by
  simp [mark,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem readLead (w : Word) :
    iterateSource CTS.next (cfg 1 (lead++w)) 4=cfg 5 (w++carrier) := by
  simp [lead,carrier,cfg,iterateSource,CTS.next,program,List.append_assoc] <;> rfl

theorem repeatCarrier : iterateSource CTS.next (cfg 5 carrier) 7=cfg 5 carrier := by rfl

end Rule30.Copper.Flag
