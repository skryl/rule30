import Rule30.PentaMirrorDates
import Rule30.RecurrentRun
import Rule30.CenterMasks

/-! A 29-cell periodic orbit. In 2706 ticks the row returns shifted
by 18. Its exact temporal period is 78474. -/
namespace Rule30.Penta.Mirror.Brake
set_option Elab.async false
set_option maxRecDepth 8192


open Packet Recurrent Center.Masks

def seed : Row := fun i => (302793085:Nat).testBit (i%29).toNat

theorem residue (t : Nat) {i j : Int} (e : i%29=j%29) :
    run seed t i=run seed t j := by
  induction t generalizing i j with
  | zero => rw [run,seed,seed,e]
  | succ t ih =>
    rw [run,step,step,ih e,ih (show (i-1)%29=(j-1)%29 by omega),
      ih (show (i+1)%29=(j+1)%29 by omega)]

def window := repeatBlock 29 302793085 8

theorem stock : Has seed (-2784) 7424 window := by
  intro i h
  rw [window,repeat_bit,decide_eq_true (by omega),Bool.true_and,seed]
  congr 1
  omega

theorem short (t : Nat) (l : t≤2706) (i : Nat) (v : i<29) :
    run seed t i=(evolve window t).testBit (2784-t+i) := by
  have a := stock.after (m:=7424-2*t) t (by omega)
  rw [a _ (by omega)]
  congr 1;omega

set_option maxHeartbeats 4000000 in
theorem shift (i : Int) : run seed 2706 i=seed (i+18) := by
  have a := stock.after (m:=107) 2706 (by decide)
  have b := a.replace (m:=107) (b:=window >>> 2724) (by decide) (by decide +kernel)
  rw [residue 2706 (show i%29=i%29%29 by omega)]
  rw [←show (-2784: Int)+↑(2706:Nat)+↑(78+(i%29).toNat:Nat)=i%29 by omega,
    ←b _ (by omega),Nat.testBit_shiftRight,window,repeat_bit,
    decide_eq_true (by omega),Bool.true_and,seed]
  congr 1
  omega

theorem spinning (q r : Nat) (i : Int) :
    run seed (2706*q+r) i=run seed r (i+18*q) := by
  induction q generalizing r i with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,Nat.add_comm (2706*q),Nat.add_assoc,run_add,
       show run seed 2706=(fun i => seed (i-(-18))) by
         funext j;rw [shift];rfl,translate,ih]
    congr 1;omega

theorem period : run seed 78474=seed := by
  funext i
  rw [show 78474=2706*29+0 by rfl,spinning,run,seed,seed]
  congr 2
  omega

end Rule30.Penta.Mirror.Brake
