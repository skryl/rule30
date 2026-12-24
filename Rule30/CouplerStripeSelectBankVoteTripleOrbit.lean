import Rule30.CouplerStripeSelectBankVoteTripleForward
import Rule30.CouplerStripeSelectBankVoteTripleBack

/-! The short and deep visits alternate every 4096 ticks.
On successive short visits both controls complement while the
open-tick target input is restored. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right

theorem head {x : Row} {c a b : Bool} {h : Nat} (u : Packed x (pack h c a b)) (i : Nat) :
    x (-4+↑i)=h.testBit i := by
  have e : pack h c a b >>> 3=h := by
    rw [Nat.shiftRight_eq_div_pow,show 2^3=8 by decide,pack]
    cases c <;> cases a <;> cases b <;> simp <;> omega
  have k := congrArg (fun w : Nat => w.testBit i) e
  simp only [Nat.testBit_shiftRight] at k
  rw [show (-4:Int)+↑i= -7+↑(3+i:Nat) by omega,u,k]

variable {x : Row} {c a b : Bool} {w : Nat}

theorem east (u : Packed x (slate c a b)) : Shared (-4) x (Depth.base true) := by
  intro i l
  rw [show i= -4+↑(i+4).toNat by omega,head u,Depth.first]

theorem move (g : Packed x w) (t : Nat) : Packed (right x t) (Select.evolve w t) := by
  intro i
  exact Select.sound (show Select.Match x (-7) w (i+2*t+1) from fun j _ => g j) t i (by omega)

theorem enter (g : Packed x (slate c a b)) : Packed (right x 4096) (call c a b) := by
  rw [←forward]
  exact move g _

theorem leave (g : Packed x (call c a b)) :
    Packed (right x 4096) (slate c (!a) (!b)) := by
  rw [←back]
  exact move g _

def date (n : Nat) := 8192*n+4096

theorem restart (g : Packed x (slate c a b)) (n : Nat) :
    Packed (right x (8192*n)) (slate c (Depth.bit a n) (Depth.bit b n)) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero,Switch.Register.start,
      show Depth.bit a 0=a by simp [Depth.bit,Depth.odd],
      show Depth.bit b 0=b by simp [Depth.bit,Depth.odd]]
    exact g
  | succ n ih =>
    rw [show 8192*(n+1)=8192*n+4096+4096 by omega,Switch.Register.add,Switch.Register.add,
      Depth.nextBit,Depth.nextBit]
    exact leave (enter ih)

theorem repeatAt (g : Packed x (slate c a b)) (n : Nat) :
    Packed (right x (date n)) (call c (Depth.bit a n) (Depth.bit b n)) := by
  rw [date,Switch.Register.add]
  exact enter (restart g n)

end Rule30.WriteChain.Select.Bank.Vote.Triple
