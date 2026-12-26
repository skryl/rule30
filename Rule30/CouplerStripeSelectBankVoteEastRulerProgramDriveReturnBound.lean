import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnCost

/-! Linear succinct bit cost in the reference board width
and the rank. The coordinate itself may be exponentially far. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxHeartbeats 900000
open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

variable {x : Row} {j : Nat} {q : Nat → Bridge.Point}

theorem dark (h : Seed x j) (t : Nat) (i : Int) (l : i+2*↑t<0) :
    right x t i=false := by
  induction t generalizing i with
  | zero => rw [Switch.Register.start,East.blank h _ (by omega)]
  | succ t ih =>
    rw [Switch.Register.advance,ih i (by omega),ih (i+1) (by omega),ih (i+2) (by omega)]
    rfl

theorem range (h : Seed x j) (a : Ranks x (2^(j+14)) q) (k : Nat) :
    (-1-Bridge.marker (q k)).toNat<2^(j+15+k) := by
  have v : East.Visit x (q k).tick (q k).slot (q k).side := a.ready _
  have z : right x (q k).tick (Bridge.marker (q k))=true := v.gap.mark
  have l : 0≤Bridge.marker (q k)+2*↑(q k).tick := by
    apply Classical.byContradiction
    intro f
    rw [dark h _ _ (by omega)] at z
    contradiction
  rw [a.time,pulse] at l
  rw [show j+15+k=1+(j+14+k) by omega,Nat.pow_add 2 1 (j+14+k),Nat.pow_one,Nat.pow_add 2 (j+14) k]
  have d := a.deep h k
  omega

theorem linear (h : Seed x j) (a : Ranks x (2^(j+14)) q) (k : Nat) (b d : Bool) :
    (wire x j (Bridge.marker (q k)) b d).length≤7*j+95+4*k := by
  have z := a.deep h k
  have r := (Nat.log2_lt (show (-1-Bridge.marker (q k)).toNat≠0 by omega)).mpr
    (range h a k)
  have p := Nat.log2_le_self (j+1)
  rw [cost]
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
