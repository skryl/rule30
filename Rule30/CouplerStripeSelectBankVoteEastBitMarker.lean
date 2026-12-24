import Rule30.CouplerStripeSelectBankVoteEastBitFrames

/-! A single initial bit changes the second marker from
depth 16 to depth 18 without changing the first marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Dial

def next (b : Bool) := 8+b.toNat

theorem nearest {x : Row} {z k : Nat} {a : Bool} (h : Fast.Top x (-19) z)
    (m : Nat) (l : 8≤k) (i : Depth.spot k a= -19+↑m)
    (b : z.testBit m=true) (f : ∀u : Fin 19,m<u.val → z.testBit u.val=false) :
    Depth.Gap x k a := by
  refine ⟨by omega,by rw [i,h,b],?_,fun e => False.elim (by omega)⟩
  intro j p q
  have v : (j+19).toNat<19 := by omega
  rw [show j= -19+↑(j+19).toNat by omega,h]
  exact f ⟨_,v⟩ (by dsimp only;omega)

theorem first (b : Bool) : Visit (row b) date 8 true :=
  ⟨clock b,by decide,nearest (source b) 4 (by decide) (by decide) (by cases b <;> decide)
    (by cases b <;> decide +kernel)⟩

theorem second (b : Bool) : Visit (row b) (date+date) (next b) false := by
  have g : East.Clock (row b) (date+date) := by
    simpa [Nat.mul_two] using multiple (clock b) 2 (by decide)
  have l : 8≤next b := by unfold next;omega
  refine ⟨g,l,nearest (receiver b) (3-2*b.toNat) l ?_ ?_ ?_⟩
  all_goals cases b <;> decide +kernel

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
