import Rule30.CouplerStripeSwitchRegisterWire

/-! A twelve-cell marker travels through the two control wires
eleven ticks before the gate result. The first two bits are
the literal opcode on the same moving row as the memory. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 6000000
open Plan.Packed (pack)

def token (x : Nat) := x==1968 || x==294 || x==2493 || x==1127

def marker (p : Bool × Bool) : Nat :=
  if p.1 then (if p.2 then 1127 else 2493)
  else (if p.2 then 294 else 1968)

def read (x : Row) (t : Nat) :=
  pack (fun i => right x t (308+↑i)) 12

def hit (x : Row) (t : Nat) := token (read x t)=true

def first (x : Row) (t : Nat) := hit x t ∧ ∀u,u<t → ¬hit x u

def strip (j : Nat) := pack (fun i => background (↑j+↑i)) 12

def sample (p : Bool × Bool) (i : Nat) :=
  (Arrival.blend (Arrival.representative p) ((8+i)%14) >>> (2*i))%2^12

theorem unique (p : Bool × Bool) (i : Fin 80) :
    token (sample p i.val)=decide (i.val=79) := by
  cases p
  decide +revert +kernel

theorem literal (p : Bool × Bool) :
    sample p 79=marker p ∧
    pair (mask p) 73=p := by
  cases p
  decide +revert +kernel

end Rule30.WriteChain.Switch.Register
