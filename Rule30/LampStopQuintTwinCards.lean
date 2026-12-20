import Rule30.LampStopQuintBinaryPin
import Rule30.LampStopQuintPin

/-!
Two independent inputs occupy single cells. A 40-tick sequence
first generates their XOR, then consumes it to store both bits
in the canonical five-state register. A single edit of the XOR
also has a certified continuation for all four input pairs.
-/
namespace Rule30.LampStop.Quint.Twin
open Borrow.Toggle (Word)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 100000000

def four {α : Type} (u v w z : α) (b o : Bool) : α :=
  if o then (if b then z else w) else (if b then v else u)

def state : Bool → Bool → State := four 0 1 2 3
def first : Bool → Bool → Word :=
  four ⟨0x380e,0xe3e3e⟩ ⟨0x2c0e,0x0ee3e⟩ ⟨0x1a18,0xcccf8⟩ ⟨0x0d18,0xcf8f8⟩

def middle : Bool → Bool → Word :=
  four ⟨0x2a69,0x00f8f⟩ ⟨0x1d69,0xefb8f⟩ ⟨0x2b69,0xbbb8f⟩ ⟨0x0c69,0xf8f8f⟩

def last : Bool → Bool → Word :=
  four ⟨0x0c09,0xbbf8f⟩ ⟨0x1c09,0xe3f8f⟩ ⟨0x0809,0xeef8f⟩ ⟨0x2e09,0x0cf8f⟩

def forced (b o e : Bool) : Word :=
  ⟨((middle b o).bits &&& 0x3eff) + 256*e.toNat, (middle b (b ^^ e)).code⟩

theorem value (b o : Bool) : (state b o).val=b.toNat+2*o.toNat := by
  cases b <;> cases o <;> rfl

theorem literal (b o : Bool) : (middle b o).bits.testBit 8=(b ^^ o) := by
  cases b <;> cases o <;> decide +kernel

theorem change (b o e : Bool) (i : Fin 14) :
    (forced b o e).bits.testBit i.val=
      if i.val=8 then e else (middle b o).bits.testBit i.val := by
  revert b o e i
  decide +kernel

theorem first_valid (b o : Bool) : Good (first b o) := by
  apply Verify.valid
  revert b o
  decide +kernel

theorem middle_valid (b o : Bool) : Good (middle b o) := by
  apply Verify.valid
  revert b o
  decide +kernel

theorem last_valid (b o : Bool) : Good (last b o) := by
  apply Verify.valid
  revert b o
  decide +kernel

theorem forced_valid (b o e : Bool) : Good (forced b o e) := by
  apply Verify.valid
  revert b o e
  decide +kernel

theorem close (b o : Bool) :
    Binary.close (initial (branch b)) (first b false) (first b o)=true := by
  revert b o
  decide +kernel

theorem first_link (b : Bool) :
    Link (initial (branch false)) (initial (branch b)) (first false false) (first b false) := by
  apply Bridge.link
  revert b
  decide +kernel

theorem next_link (b o : Bool) :
    Link (first false false) (first b o) (middle false false) (middle b o) := by
  apply Bridge.link
  revert b o
  decide +kernel

theorem later_link (b o : Bool) :
    Link (middle false false) (middle b o) (last false false) (last b o) := by
  apply Bridge.link
  revert b o
  decide +kernel

theorem last_link (b o : Bool) :
    Link (last false false) (last b o) (initial (state false false)) (initial (state b o)) := by
  apply Bridge.link
  revert b o
  decide +kernel

end Rule30.LampStop.Quint.Twin
