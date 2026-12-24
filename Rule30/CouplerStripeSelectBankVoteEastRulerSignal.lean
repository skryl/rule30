import Rule30.CouplerStripeSelectBankVoteEastRulerSource
import Rule30.CouplerStripeSelectBankVoteEastRulerRebase
import Rule30.CouplerStripeSelectBankVoteEastRulerWord

/-! Answers and immediate-transfer flags at selected
sites on the source chain. Both are read on the original orbit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def bit (x : Row) (j : Nat) (p : Point) (k : Nat) := Bridge.output x j p k

def delay (x : Row) (j : Nat) (p : Point) (k : Nat) :=
  Flow.pause x j (Depth.slot p.slot) (Bridge.first p) (k+1)

def immediate (x : Row) (j : Nat) (p : Point) (k : Nat) :=
  decide (delay x j p k=0)

theorem guard (x : Row) (j : Nat) (p : Point) (k : Nat) :
    immediate x j p k=true ↔ Relay.Immediate x j p k := by
  rw [immediate,decide_eq_true_iff]
  rfl

theorem first (p : Point) (m d : Nat) :
    Bridge.first (send p (m+d))=(p.tick+p.tick)*d+Bridge.first (send p m) := by
  unfold Bridge.first Rise.start Flow.begin
  rw [shifted,Nat.add_assoc]
  rfl

theorem bit_shift (x : Row) (j : Nat) (p : Point) (m d k : Nat) :
    bit x j (send p (m+d)) k=bit (right x ((p.tick+p.tick)*d)) j (send p m) k := by
  rw [bit,bit,Bridge.output,Bridge.output,first,output]
  rfl

theorem delay_shift (x : Row) (j : Nat) (p : Point) (m d k : Nat) :
    delay x j (send p (m+d)) k=delay (right x ((p.tick+p.tick)*d)) j (send p m) k := by
  rw [delay,delay,first,pause]
  rfl

theorem date_shift (x : Row) (j : Nat) (p : Point) (m d k : Nat) :
    Bridge.date x j (send p (m+d)) k=(p.tick+p.tick)*d+
       Bridge.date (right x ((p.tick+p.tick)*d)) j (send p m) k := by
  rw [Bridge.date,Bridge.date,first,date]
  rfl

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
