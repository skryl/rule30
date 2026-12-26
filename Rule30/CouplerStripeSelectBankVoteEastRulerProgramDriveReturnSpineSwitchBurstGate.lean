import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchBurstLocal

/-! On the same orbit, a transient four-target controlled
write enables a fifth operation. Its expression refers to
the two updated registers at offsets two and four, and the
current contents of another independent input. At offset
sixty-four all ten leading cells are restored. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


variable {x : Row} {o : Int} {t n k d : Nat}

def pulseBit (x : Row) (t : Nat) (o : Int) :=
  read x t o 3 ^^ read x (t+2) o 3

def commandBit (x : Row) (t : Nat) (o : Int) :=
  pulseBit x t o && (read x t o 5 ==
    (read x t o 1 && !(read x (t+2) o 3 && read x (t+4) o 4)))

structure Run (x : Row) (t : Nat) (o : Int) : Prop where
  written : Effect x t o 2 3 (first x t o)
  actual : pulseBit x t o=first x t o
  copied : Effect x t o 4 4 (pulseBit x t o)
  third : Effect x t o 8 6 (pulseBit x t o)
  fourth : Effect x t o 16 7 (pulseBit x t o)
  condition : commandBit x t o=second x t o
  fifth : Effect x t o 32 9 (commandBit x t o)
  restored : ∀i,i≤9 → read x (t+64) o i=read x t o i

theorem operate (h : guard x t o 64) : Run x t o := by
  obtain ⟨u,v,a,b,c,r⟩ := good x t o
  obtain ⟨f,g⟩ := command x t o
  rw [f] at u v a b
  rw [g] at c
  have p : Effect x t o 2 3 (first x t o) :=
    shown h (by decide) (by decide) u
  have q : Effect x t o 4 4 (first x t o) :=
    shown h (by decide) (by decide) v
  have y : pulseBit x t o=first x t o := by
    rw [pulseBit,p.update,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  have z : commandBit x t o=second x t o := by
    rw [commandBit,y,p.update,q.update]
    exact (gate ..).symm
  refine ⟨p,y,?_,?_,?_,z,?_,?_⟩
  · rw [y];exact q
  · rw [y];exact shown h (by decide) (by decide) a
  · rw [y];exact shown h (by decide) (by decide) b
  · rw [z];exact shown h (by decide) (by decide) c
  intro i l
  rw [read,show o-↑i=o-9+↑(9-i:Nat) by omega,evolve h (by omega),r,bit _ _ _ _ l]

theorem brief (h : guard x t o n) (q : 2≤n) :
    Effect x t o 2 3 (first x t o) := by
  rw [←(command x t o).1]
  exact shown h q (by decide) (good x t o).1

theorem whileLive (h : Run x t o) :
    read x (t+33) o 10=(read x (t+32) o 10 ^^
      ((read x t o 9 ^^ commandBit x t o) || read x t o 8)) := by
  have e := h.fifth.update
  have f := h.fifth.restored 8 (by decide)
  unfold read at *
  rw [show t+33=t+32+1 by omega,Switch.Register.advance,
    show o-↑(10:Nat)+1=o-↑(9:Nat) by omega,show o-↑(10:Nat)+2=o-↑(8:Nat) by omega,e,f]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector.Burst
