import Rule30.BobbinLogicTailMirrorCarrySelectSize
import Rule30.BobbinLogicReturnRotate
import Rule30.ForwardLoomBobbinDuetReset

/-! The rightmost 2s in the first layout can merge with the leftmost
1s at a later cut of the same binary FIFO. This rules out treating
their separate sweep lengths as independently testable registers. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

theorem toTwos (n : Nat) : send 0 (ones n)=⟨0,twos n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ones,List.replicate_succ]
    exact congrArg (pre [2]) ih

theorem recut {w : Word} {t : Nat} (u : Tape) (m n : Nat)
    (h : read w t=⟨0,ones n++u++twos m⟩) :
    ∃s, t≤s ∧ read w s=⟨0,u++twos (m+n)⟩ := by
  rw [List.append_assoc] at h
  obtain ⟨s,e,g⟩ := Rotate.portion h (toTwos n)
  rw [List.append_assoc,twos,twos,←Action.rep.add] at g
  exact ⟨s,e,g⟩

theorem merge (u : Tape) (m n : Nat) :
    drains ⟨0,ones n++u++twos m⟩ ↔ drains ⟨0,u++twos (m+n)⟩ := by
  let w := Energy.literal 0 (ones n++u++twos m)
  have h : read w 0=⟨0,ones n++u++twos m⟩ := Energy.install _ _
  obtain ⟨s,_,z⟩ := recut u m n h
  rw [←h,←z,←Duet.rest,←Duet.rest]

theorem merged (s : Registers) (c : Tape) :
    drains ⟨0,s.data c⟩ ↔ drains ⟨0,marker s.bit++c++twos (s.east+s.west)⟩ := by
  rw [Registers.data,List.append_assoc (ones _) (marker _) c]
  exact merge _ _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Select
