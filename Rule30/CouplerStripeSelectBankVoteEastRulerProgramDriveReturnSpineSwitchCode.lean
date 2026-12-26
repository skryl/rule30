import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveTrace

/-! A fixed 34-cell eastern suffix. Its five inputs are single
sites. Equality at two literal pins chooses between two
physical targets and sends the selected bit to a fixed
downstream register. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000


def code (p q a b e : Bool) :=
  0x20001de80+262144*p.toNat+131072*q.toNat+16*a.toNat+2*b.toNat+e.toNat

def command (p q : Bool) := !q ^^ p
def select (c a b : Bool) := if c then a else b

def addr (c : Bool) : Int := if c then -29 else -32
def pin (c : Bool) : Nat := if c then 4 else 1

theorem literal (p q a b e : Bool) :
    let u := code p q a b e
    u<2^34 ∧ u.testBit 33=true ∧ u.testBit 19=false ∧
    u.testBit 18=p ∧ u.testBit 17=q ∧ u.testBit 5=false ∧
    u.testBit 4=a ∧ u.testBit 2=false ∧ u.testBit 1=b ∧ u.testBit 0=e := by
  decide +revert +kernel

def diff (u t : Nat) := walk u t ^^^ u

def works (p q a b e : Bool) : Bool :=
  let u := code p q a b e
  let c := command p q
  let y := walk u 2048
  ((diff u 64 >>> 18) == 1) && ((diff u 128 >>> 17) == 1) &&
    (((y ^^^ u) >>> pin c) == 1) &&
    (y.testBit 4 == (a ^^ c)) && (y.testBit 1 == (b ^^ !c)) &&
    ((walk u 2240).testBit 0 == (e ^^ select c a b))

theorem verified (p q a b e : Bool) : works p q a b e=true := by
  cases p <;> cases q <;> cases a <;> decide +revert +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
