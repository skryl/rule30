import Rule30.CouplerStripeSelectLatchPacket

/-! A two-bit state has an address and a separate stored value. Save, overwrite, read and conditionally change the stored value. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

inductive Op where
  | save | zero | one | toggle | set | clear | read | keep

def addr : Op → Bool → Bool → Bool
  | .save,_,_ | .zero,_,_ => false
  | .one,_,_ => true
  | .read,b,p => b || p
  | _,b,_ => b

def value : Op → Bool → Bool → Bool
  | .save,b,_ => b
  | .toggle,b,p => p ^^ b
  | .set,b,p => p || b
  | .clear,b,p => p && !b
  | _,_,p => p

def word : Op → Nat
  | .save => 786
  | .zero => 55784
  | .one => 4015
  | .toggle => 224
  | .set => 288
  | .clear => 376
  | .read => 502
  | .keep => 58

def frame (r : Op) (v : Nat) := evolve (word r ||| (v <<< 16)) 8 % 1024

def after (r : Op) (v : Nat) := evolve (frame r v) 2

def base (r : Op) := frame r 38

theorem width (r : Op) : word r<2^16 := by cases r <;> decide

theorem program (r : Op) (b p z : Bool) :
    valid (after r (code b p z)) (addr r b p) (value r b p) := by
  unfold valid
  cases r <;> decide +revert +kernel

theorem marker (b p z : Bool) : (after .read (code b p z)).testBit 1=true := by
  decide +revert +kernel

theorem same (r : Op) (b p z : Bool) (t : Nat) (l : t<2) :
    Gate.observe (frame r (code b p z)) t=Gate.observe (base r) t := by
  have h (s : Fin 2) :
      Gate.observe (frame r (code b p z)) s.val=Gate.observe (base r) s.val := by
    clear l t
    cases r <;> decide +revert +kernel
  exact h ⟨t,l⟩

end Rule30.WriteChain.Select.Latch
