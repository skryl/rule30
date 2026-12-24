import Rule30.CouplerStripeBankForkPacking

/-! Kernel checkpoints use groups of four steps. These equalities relate them to the original unmodified Rule 30 orbit at every endpoint. -/
namespace Rule30.WriteChain.Bank.ForkCheck
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order.Bridge.Bank
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {x : Row} {t w : Nat}

theorem chop (n i : Nat) : (mask n).testBit i=decide (i<n) := by
  rw [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]

theorem trim (a : holds x t w) : holds x t (Nat.land w (mask 214124)) := by
  intro i l
  change (w &&& mask 214124).testBit i=_
  rw [Nat.testBit_and,chop,decide_eq_true l,Bool.and_true,a i l]

theorem period (h : tail x) (a : holds x t w) (c : t%4=0) :
    holds x (t+4) (turn w) := by
  have b := step h (step h (step h (step h a)))
  have z : Shield.drive t=0 := by rw [Shield.drive,c];rfl
  have z1 : Shield.drive (t+1)=0 := by rw [Shield.drive,if_pos (by omega)]
  have z2 : Shield.drive (t+2)=1 := by rw [Shield.drive,if_neg (by omega)]
  have z3 : Shield.drive (t+3)=1 := by rw [Shield.drive,if_neg (by omega)]
  change holds x (t+4) (pulse (pulse (pulse (pulse w (Shield.drive t)) (Shield.drive (t+1)))
    (Shield.drive (t+2))) (Shield.drive (t+3))) at b
  rw [z,z1,z2,z3] at b
  exact trim b

theorem advance (h : tail x) (a : holds x t w) (c : t%4=0) (n : Nat) :
    holds x (t+4*n) (blocks w n) := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,blocks]
    exact period h ih (by omega)

theorem shared {y : Row} {s z : Nat} (h : tail x) (g : tail y)
    (a : holds x t w) (b : holds y s z)
    (e : prefixOf w=prefixOf z) (l : t%4=s%4) :
    Agree 214123 (ray x t) (ray y s) := by
  intro j p
  by_cases u : j≤0
  · have f (k : Nat) : ray background k=ray background (k%4) := by
      have v := Carrier.add background (4*(k/4)) (k%4)
      rw [Strip.Head.Train.Compare.Order.Bridge.Bank.period,show 4*(k/4)+k%4=k by omega] at v
      exact v
    have v : Agree 0 x background := h
    have r : Agree 0 y background := g
    rw [v.after _ _ u,r.after _ _ u,f t,f s,l]
  have m := congrArg (fun n => Nat.testBit n (j-1).toNat) e
  simp only [prefixOf,Nat.testBit_and,chop,decide_eq_true (show (j-1).toNat<214123 by omega),
    Bool.and_true,a (j-1).toNat (by omega),b (j-1).toNat (by omega),show (↑(j-1).toNat:Int)+1=j by omega] at m
  exact m

theorem read (a : holds x t w) : ray x t 214124=lastBit w := (a 214123 (by decide)).symm

end Rule30.WriteChain.Bank.ForkCheck
