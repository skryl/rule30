import Rule30.TwinRelayClock

/-!
Every packet writes the next raw command. Replacing just that cell
selects either input value for the following packet, while leaving
the incoming triple and the unread data unchanged.
-/
namespace Rule30.Twin.Loop
open RingScan

def view (p : Script) (v : Bool) (k : Nat) := atTime (input p v) (tick k)

def test (p : Script) (v : Bool) (k : Nat) (w : Bool) :=
  atTime (replace (view p v k) (address k) (!w)) (tick (k+1)-tick k)

variable (p : Script) (v : Bool) (k : Nat)

theorem seen (i : Nat) (h : i<span (3*k)) :
    view p v k i=stage p v k i := clock_read _ _ _ h

theorem command_bit :
    view p v k (address k)=(!eval p v k) := by
  have := room k
  rw [seen _ _ _ _ (by omega)]
  exact (invariant p v k).bit

theorem raw_program (j : Nat) (a : j<42) :
    view p v k (address k+4+j)=(p k).bits j := by
  have := room k
  rw [seen _ _ _ _ (by omega)]
  exact (running p v k).payload j a

theorem written :
    view p v (k+1) (address k+45)=eval p v (k+1) ∧
    view p v (k+1) (address k+11)=(p k).live (eval p v k) ∧
    view p v (k+1) (address (k+1))=(!view p v (k+1) (address k+45)) := by
  have z := room (k+1)
  rw [step_at] at z
  have a := (answers p v k).2
  rw [command_bit,seen p v (k+1) (address k+45) (by omega),
    seen p v (k+1) (address k+11) (by omega),a.1,a.2]
  exact ⟨rfl,rfl,rfl⟩

theorem propagated (w : Bool) (i : Nat) (h : i<span (3*k)) :
    test p v k w i=passes (replace (stage p v k) (address k) (!w)) 3 i := by
  rw [test,restart _ _ _ h]
  apply prefix_equal _ 3 i h
  intro r hr
  rw [replace,replace,seen _ _ _ _ hr]

theorem feedback (w : Bool) :
    test p v k w (address k+45)=(p k).act w ∧
    test p v k w (address k+11)=(p k).live w ∧
    test p v k w (address (k+1))=(!(p k).act w) := by
  have a := (running p v k).replace w
  have z := room k
  rw [step_at,propagated _ _ _ _ _ (by omega),propagated _ _ _ _ _ (by omega),
    propagated _ _ _ _ _ (by omega)]
  exact ⟨a.after.2.1,a.after.2.2,a.transfer.bit⟩

theorem untouched (w : Bool) (i : Nat) (h : i≠address k) :
    replace (view p v k) (address k) (!w) i=view p v k i := if_neg h

theorem changes (c : Instruction) : c.live false≠c.live true := by
  cases c with
  | pair op => rw [Instruction.live,Instruction.live];cases op.diff <;> decide
  | gate h _ _ => rw [Instruction.live,Instruction.live];cases h <;> decide

theorem every_packet :
    test p v k false (address k+11)≠test p v k true (address k+11) := by
  rw [(feedback p v k false).2.1,(feedback p v k true).2.1]
  exact changes _

theorem actual (i : Nat) :
    view p v k i=run (row (input p v)) (tick k) (↑(tick k)-↑i) := by
  rw [view,atTime,Cascade.frame]
  simp

end Rule30.Twin.Loop
