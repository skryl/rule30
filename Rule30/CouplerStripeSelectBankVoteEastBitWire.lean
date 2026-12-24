import Rule30.CouplerStripeSelectBankVoteEastBitActive
import Rule30.CouplerStripeSelectBankVoteEastBitSender

/-! The sender writes 1, waits one tick and hands
off B = b XOR K. Its physical guard and both operands are
checked on the trajectory with arbitrary western data. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bit
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Wire (x : Row) (s : Nat) (w : Bool) : Prop where
  visit : Visit x s 8 true
  link : Link x s 8 true
  high : Rise.first x s 8 true=true
  other : right x (s+12) (-18)=(!w)
  hold : East.pause x s 8 true=1
  handoff : Rise.follow x s 8 true=s+14
  xor : Rise.second x s 8 true=w
  cell : right x (s+14) (-18)=w

variable {x : Row} {b : Bool} {t : Nat}

theorem wire (h : Active x b t) :
    Wire x (t+date) (b ^^ right x t (-18)) := by
  obtain ⟨u,g⟩ := sendAt h
  obtain ⟨a,c,e,f,d⟩ := produced (source b)
  have a' : right x (t+date+12) (-17)=true := by
    rw [Nat.add_assoc,copyAt h _ _ (by decide),a]
  have c' : right x (t+date+12) (-18)=(!(b ^^ right x t (-18))) := by
    rw [Nat.add_assoc,Switch.Register.add,bit18 h.now,c]
    exact (show ∀a d : Bool,(!a ^^ d)=(!(a ^^ d)) by decide) _ _
  have m : Flow.First x (Depth.slot 8) (Rise.start (t+date) 8 true) 1 := by
    have v : Rise.start (t+date) 8 true=t+date+12 := rfl
    rw [v,show Depth.slot 8= -17 by decide]
    refine ⟨?_,?_⟩
    · intro i l
      rw [show i=0 by omega,Nat.add_zero,Nat.add_assoc,copyAt h _ _ (by decide)]
      exact e
    rw [show t+date+12+1=t+(date+13) by omega,copyAt h _ _ (by decide)]
    exact f
  have r := Flow.same g.gate.toFirst m
  have y : Rise.follow x (t+date) 8 true=t+date+14 := by
    rw [follows,r,Flow.endAt]
    rfl
  have z : right x (t+date+14) (-18)=(b ^^ right x t (-18)) := by
    rw [Nat.add_assoc,Switch.Register.add,bit18 h.now,d]
  refine ⟨u,g,?_,c',r,y,?_,z⟩
  · rw [Rise.readFirst]
    exact a'
  rw [Rise.readSecond,y,Rise.secondary,show Depth.slot 8-1= -18 by decide]
  exact z

end Rule30.WriteChain.Select.Bank.Vote.East.Bit
