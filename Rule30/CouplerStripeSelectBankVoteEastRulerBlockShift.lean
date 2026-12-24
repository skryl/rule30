import Rule30.CouplerStripeSelectBankVoteEastRulerBlockRepeat

/-! Translate an arbitrary phase by one or more
whole blocks. The guard delays and answers can then be compared
using their common starting time. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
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

variable {x : Row} {j n m d k : Nat} {p r : Point}

theorem first_shift (p r : Point) (m d : Nat) :
    Bridge.first (atBlock p r (m+d))=period p*d+Bridge.first (atBlock p r m) := by
  unfold Bridge.first Rise.start Flow.begin
  simp only [atBlock,Nat.mul_add]
  omega

theorem bit_shift (x : Row) (j : Nat) (p r : Point) (m d k : Nat) :
    bit x j (atBlock p r (m+d)) k=bit (right x (period p*d)) j (atBlock p r m) k := by
  rw [bit,bit,Bridge.output,Bridge.output,first_shift,Ruler.output]
  rfl

theorem delay_shift (x : Row) (j : Nat) (p r : Point) (m d k : Nat) :
    delay x j (atBlock p r (m+d)) k=delay (right x (period p*d)) j (atBlock p r m) k := by
  rw [delay,delay,first_shift,Ruler.pause]
  rfl

theorem date_shift (x : Row) (j : Nat) (p r : Point) (m d k : Nat) :
    Bridge.date x j (atBlock p r (m+d)) k=period p*d+
       Bridge.date (right x (period p*d)) j (atBlock p r m) k := by
  rw [Bridge.date,Bridge.date,first_shift,Ruler.date]
  rfl

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
