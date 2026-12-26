import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogic

/-!
The suffix 3,4 restricts an arbitrary eastern register so that
command 6 is a literal conditional read. It selects between a new
data cell and the complement of the last computed contact.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def three : Op := ⟨1,true⟩
def four : Op := ⟨2,false⟩
def six : Op := ⟨3,false⟩

def afterThree : Nat := 0x80828082408080c280820080408080c2808280404080008080c20080408080c2
def afterFour : Nat := 0x100080091000881018118001100108010000080810008000180180011001081

theorem checkThree : check three (ones 256) afterThree=ones side := by decide +kernel
theorem checkFour : check four afterThree afterFour=ones side := by decide +kernel

def prepare (w : Nat) := transfer four (transfer three w)

theorem domain (w : Nat) : accepts afterFour (prepare w)=true :=
  transition checkFour (transition checkThree (any w))

def choose (feedback data control : Bool) := if control then data else !feedback

def read (w : Nat) := choose (w.testBit 0) (w.testBit 4) (w.testBit 6)

theorem checkRead : ∀v : Fin 256,afterFour.testBit v.val=true → call six v.val=read v.val := by
  decide +kernel

theorem select (w : Nat) : call six (prepare w%256)=read (prepare w) := by
  have q := checkRead ⟨prepare w%256,by omega⟩ (domain w)
  refine q.trans ?_
  simp only [read,show 256=2^8 by rfl,Nat.testBit_mod_two_pow,
    decide_eq_true (show 0<8 by decide),decide_eq_true (show 4<8 by decide),
    decide_eq_true (show 6<8 by decide),Bool.true_and]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic
