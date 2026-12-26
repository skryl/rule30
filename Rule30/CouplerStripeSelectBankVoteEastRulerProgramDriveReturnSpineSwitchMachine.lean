import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMultiplex

/-! The complete five-bit return law. A current operand
becomes an input to the following accumulator update.
All five sites can start independently. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000


structure Machine where
  g : Bool
  z : Bool
  u : Bool
  v : Bool
  w : Bool
  deriving DecidableEq

namespace Machine

def data (r : Machine) := long false r.g r.z r.u r.v r.w

def address (r : Machine) := r.z ^^ r.g
def source (r : Machine) := r.v ^^ (r.g && r.u)

def next (r : Machine) : Machine :=
  ⟨!r.g,r.address,r.u ^^ r.address,r.v ^^ !(r.address ^^ (!r.g && r.u)),
    r.w ^^ !(!r.z && r.source)⟩

theorem verified (g z u v : Bool) :
    let r : Machine := ⟨g,z,u,v,false⟩
    walk r.data 8192=r.next.data := by
  cases g <;> cases z <;> cases u <;> cases v <;> decide +kernel

theorem flip (g z u v : Bool) :
    let r : Machine := ⟨g,z,u,v,false⟩
    let h : Machine := ⟨g,z,u,v,true⟩
    h.data=(r.data ^^^ 1) ∧ h.next.data=(r.next.data ^^^ 1) := by
  decide +revert +kernel

theorem simulate (r : Machine) : walk r.data 8192=r.next.data := by
  rcases r with ⟨g,z,u,v,w⟩
  cases w
  · exact verified g z u v
  rw [(flip g z u v).1,lowXor,verified,(flip g z u v).2]

end Machine

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
