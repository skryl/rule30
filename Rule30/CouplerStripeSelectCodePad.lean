import Rule30.CouplerStripeSelectCodeInverse

/-! For a passive preimage, the block is already present
before the transfer. At the transfer instant the entire remaining
data region equals its prescribed image. -/
namespace Rule30.WriteChain.Select.Code
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)

def pad (y : Row) (i : Int) (r : Record) : Row := fun j =>
  if j<i then y j else (word r).testBit (j-i).toNat

def build (y : Row) (i : Int) (r : Record) (n : Nat) := rewind (pad y i r) (i+11) (delay n)

theorem row (y : Row) (i : Int) (r : Record) (k : Nat) :
    pad y i r (i+↑k)=(word r).testBit k := by
  rw [pad,if_neg (by omega),show (i+↑k-i).toNat=k by omega]

theorem padBlank (y : Row) (i : Int) (r : Record) : Shared (i+11) (pad y i r) blanks := by
  intro j u
  rw [pad,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width r)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem cycle (y : Row) (i : Int) (r : Record) (n : Nat) :
    Cycle (pad y i r) i (delay n) := by
  intro j u
  let k := (j-i).toNat
  have m : Match (pad y i r) i (word r) (k+2*delay n+1) := fun j _ => row y i r j
  rw [show j=i+↑k by unfold k;omega,sound m (delay n) k (by omega),row,delay,periodic]

theorem produced (y : Row) (i : Int) (r : Record) (n : Nat) :
    right (build y i r n) (delay n)=pad y i r :=
  restore (padBlank y i r) _

theorem prepared (y : Row) (i : Int) (r : Record) (n : Nat) :
    Shared i (build y i r n) (pad y i r) := by
  have e := padBlank y i r
  apply recover (a:=i+11) (delay n)
  · intro j l
    rw [build,still e _ _ l,e _ l]
  rw [produced]
  exact fun j l => (cycle y i r n j l).symm

theorem cells (y : Row) (i : Int) (r : Record) (n k : Nat) :
    build y i r n (i+↑k)=(word r).testBit k := by
  rw [prepared y i r n _ (by omega),row]

end Rule30.WriteChain.Select.Code
