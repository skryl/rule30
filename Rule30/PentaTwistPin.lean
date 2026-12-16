import Rule30.PentaTwistDisplay

/-! Toggling the first raw input changes two physical input sites.
One tick later exactly one cell carries that change. Its value is
the generated digit and recurs on the same ray every 17 ticks. -/
namespace Rule30.Penta.Slant.Twist
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance (launch)
set_option Elab.async false
variable (x y : Bool) (k : Nat) (w : Word)

theorem away (i : Int) (h : i<launch k w.length+79 ∨ launch k w.length+80<i) :
    board x y k w i=board (!x) y k w i := by
  dsimp only [board,Balance.Socket.panel,carrier]
  split
  · rfl
  rename_i c
  split
  · have p : first.testBit (i-launch k w.length).toNat=false := by
      rw [show first=2^79+2^80 by decide +kernel]
      by_cases l : (i-launch k w.length).toNat<79
      · rw [Nat.add_comm,Nat.testBit_two_pow_add_gt (show (i-launch k w.length).toNat<80 by omega),
          Nat.testBit_two_pow]
        simp [show 79≠(i-launch k w.length).toNat by omega]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (show (2:Nat)^79+2^80<2^81 by decide +kernel) (Nat.pow_le_pow_right (by decide) (by omega)))
    cases x <;> simp [patch,Nat.testBit_xor,p]
  rfl

theorem shared : ∀ x y : Bool, ∀ i : Fin 3,
    (film x y 1).testBit (77+i.val)=(film (!x) y 1).testBit (77+i.val) := by
  decide +kernel

theorem collapse :
    change (board x y k w) 1 (launch k w.length+81)=run (board (!x) y k w) 1 := by
  funext i
  rw [change]
  split
  · rename_i e
    rw [e,(gate x y k w).2.2.2,(gate (!x) y k w).2.2.2]
    cases x <;> cases y <;> rfl
  rename_i e
  by_cases h : launch k w.length+78≤i ∧ i<launch k w.length+81
  · let j : Fin 3 := ⟨(i-launch k w.length-78).toNat,by omega⟩
    rw [show i=launch k w.length+↑(1:Nat)+↑(77+j.val) by unfold j;dsimp;omega,
      sample _ _ _ _ _ _ (by omega),sample _ _ _ _ _ _ (by omega)]
    exact shared x y j
  rw [run,run,step,run,run,step,away _ _ _ _ (i-1) (by omega),
    away _ _ _ _ i (by omega),away _ _ _ _ (i+1) (by omega)]

theorem echo (t : Nat) (h : t%17=1) :
    run (board x y k w) t (launch k w.length+↑t+80)=(x ^^ y) := by
  have g : run (board y y k w) t (launch k w.length+↑t+80)=false := by
    rw [show (80:Int)=↑(80:Nat) by rfl,sample _ _ _ _ _ _ (by decide),periodicMod,h]
    exact ((checks y y).2.2.2.2.2.2).trans (by simp)
  by_cases z : x=y
  · subst x;simpa using g
  have a : Rightmost (board x y k w) (board y y k w) (launch k w.length+80) := by
    have p : y=(!x) := by cases x <;> cases y <;> first | rfl | contradiction
    refine ⟨by rw [(gate x y k w).1,(gate y y k w).1];exact z,?_⟩
    intro i hi
    exact (away x y k w i (Or.inr hi)).trans (congrArg (fun q => board q y k w i) p.symm)
  have r := (a.after t).1
  rw [show launch k w.length+80+↑t=launch k w.length+↑t+80 by omega,g] at r
  simp at r
  rw [r]
  cases x <;> cases y <;> first | rfl | contradiction

end Rule30.Penta.Slant.Twist
