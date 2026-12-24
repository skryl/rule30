import Rule30.Period20MemoryBankField

/-! A common schedule at all physical tile depths. Two initial rows differ at exactly one site. The complete input half-lines for a selected write still differ at just that site when each relevant epoch starts. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace Bank
open Packet (Has trit)

def aim (r : Nat) : Int := -9-20*↑r
def arrive (r m : Nat) := 24+(epoch (20*r) m+12*r)

theorem wires : ∀b : Bool,
    let w := trit.state (Ruler.pulse b)
    w.testBit 10=true ∧ w.testBit 11=(!b) ∧ w.testBit 12=(!b) := by decide +kernel

variable (z y : Bool)

theorem deliver (r m : Nat) :
    let x := frame (input z y) (arrive r m)
    x (aim r)=true ∧ x (aim r+1)=(!flag z y) ∧ x (aim r+2)=(!flag z y) := by
  have p := (engine z y).approach (20*r) m r ((engine z y).distance (20*r))
  change Has (frame (afterLaunch z y) (epoch (20*r) m+(12*0+12*r)))
    (-20*↑r) 16 (trit.state (Ruler.pulse (flag z y))) at p
  rw [Nat.mul_zero,Nat.zero_add] at p
  have u (i : Nat) (l : i<16) := (p i l).symm
  have e := u 10 (by decide)
  have f := u 11 (by decide)
  have g := u 12 (by decide)
  rw [aligned,(wires (flag z y)).1] at e
  rw [aligned,(wires (flag z y)).2.1] at f
  rw [aligned,(wires (flag z y)).2.2] at g
  rw [show -20*(r:Int)+↑(10:Nat)-19=aim r by unfold aim;omega] at e
  rw [show -20*(r:Int)+↑(11:Nat)-19=aim r+1 by unfold aim;omega] at f
  rw [show -20*(r:Int)+↑(12:Nat)-19=aim r+2 by unfold aim;omega] at g
  exact ⟨e,f,g⟩

theorem write (r m : Nat) :
    frame (input z y) (arrive r m+1) (aim r)=flag z y := by
  obtain ⟨a,b,c⟩ := deliver z y r m
  rw [evolve,a,b,c]
  cases flag z y <;> rfl

theorem current (r m : Nat) :
    let t := epoch (20*r) m
    frame (input z y) (arrive r m+1) (aim r)=
      !(frame (input z y) t 17 && frame (input z y) t 18) := by
  dsimp only
  rw [write,periodic z y _ _ _ (by decide),periodic z y _ _ _ (by decide),
    (pins z y).2.1,(pins z y).2.2]
  rfl

theorem onePin (r m : Nat) (j : Int) (l : aim r≤j) :
    frame (input z false) (epoch (20*r) m) j≠
    frame (input z true) (epoch (20*r) m) j ↔ j=18 := by
  have u : -19-↑(20*r:Nat)≤j := by unfold aim at l;omega
  rw [region z false _ _ _ u,region z true _ _ _ u,lone]

theorem controlled (r m : Nat) :
    (frame (input z false) (arrive r m+1) (aim r)≠
      frame (input z true) (arrive r m+1) (aim r)) ↔ z=true := by
  rw [write,write]
  cases z <;> decide

end Bank

end Rule30.Period20.Memory
