import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchRelayTable

/-! One fixed five-register controller and six program
cells. Both launches see exactly the same two freely
chosen tables, with opposite raw incoming selectors. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 7000000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def nibble (t : Table) := t.lo.toNat+2*t.hi.toNat

def mask (u v : Table) := match nibble u,nibble v with
  | 0,0 => 62 | 0,1 => 61 | 0,2 => 60 | 0,_ => 63
  | 1,0 => 47 | 1,1 => 45 | 1,2 => 44 | 1,_ => 46
  | 2,0 => 37 | 2,1 => 39 | 2,2 => 38 | 2,_ => 36
  | _,0 => 1  | _,1 => 3  | _,2 => 2  | _,_ => 0

def code (u v : Table) := 0x10000ef41040+mask u v

def row (u v : Table) := install (fun _ => false) (-44) (code u v)

def triple (q j n : Nat) :=
  decode n (q.testBit (j+2)) (q.testBit (j+1)) (q.testBit j)

def delay (q : Nat) :=
  if q.testBit 4 then if (hop q).testBit 4 then 2 else 1 else 0

def Ready (q : Nat) (u v : Table) (s : Bool) :=
  let y := walk q 3
  q.testBit 6=s ∧ q.testBit 7=true ∧ (hop q).testBit 7=false ∧
    triple q 3 1=u ∧ (walk y (delay y)).testBit 4=false ∧ triple y 0 (delay y)=v

instance (q : Nat) (u v : Table) (s : Bool) : Decidable (Ready q u v s) := by
  unfold Ready;infer_instance

theorem checked (u v : Table) :
    let q := walk (code u v) 988
    Ready q u v true ∧ Ready (walk q 8192) u v false := by
  rcases u with ⟨a,b⟩
  rcases v with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Relay.Dual
