import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchMachine

/-! Four observations on an evolving five-bit board.
The output of the first controlled update appears as a
raw bit and drives the next return. A four-phase address
and a second nonlinear address both choose between the
same pair of current inputs. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Machine
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000


def atRay (r : Machine) (t j : Nat) := (walk r.data t).testBit j

def Slots (r : Machine) : Prop :=
  r.atRay 194 1=r.source ∧
  r.atRay 278 0=(r.w ^^ select (r.g && r.z) r.u r.v) ∧
  r.atRay 652 2=(r.u ^^ r.address) ∧
  r.atRay 652 1=(r.v ^^ !r.address) ∧
  r.atRay 988 0=(r.w ^^ select r.address r.u r.v)

instance (r : Machine) : Decidable (Slots r) := by unfold Slots;infer_instance

theorem atLow (g z u v : Bool) : Slots ⟨g,z,u,v,false⟩ := by
  cases g <;> cases z <;> cases u <;> cases v <;> decide +kernel

theorem edited (g z u v : Bool) (t j : Nat) :
    let l : Machine := ⟨g,z,u,v,false⟩
    let h : Machine := ⟨g,z,u,v,true⟩
    h.atRay t j=(l.atRay t j ^^ (1:Nat).testBit j) := by
  dsimp only [atRay]
  rw [(flip g z u v).1,lowXor,Nat.testBit_xor]

theorem slots (r : Machine) : Slots r := by
  rcases r with ⟨g,z,u,v,w⟩
  cases w
  · exact atLow g z u v
  obtain ⟨a,b,c,d,e⟩ := atLow g z u v
  unfold Slots
  rw [edited g z u v 194 1,edited g z u v 278 0,edited g z u v 652 2,
    edited g z u v 652 1,edited g z u v 988 0,a,b,c,d,e]
  simp only [Nat.testBit_one_zero,show (1:Nat).testBit 1=false by decide,
    show (1:Nat).testBit 2=false by decide,Bool.xor_false,Bool.false_xor,Bool.true_xor,
    Bool.xor_true,and_true,true_and]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Machine
