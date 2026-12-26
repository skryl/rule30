import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnRun
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnPeriod

/-! Each slot can be used before the previous full return
bound. This schedule is independent of all bits, addresses,
instructions and the total length of the program. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (Cycle)
attribute [local irreducible] cell tile link header Switch.Register.right

def early (m i : Nat) := 256*4^(10+22*i)*(m+1)-6

variable {x : Row} {op c : Bool} {rs ss : List Order} {r : Order} {t : Nat}

theorem atReturn (h : Installed x op c (tape (rs++r::ss))) (l : 6≤t)
    (cycle : Cycle x (position rs.length-2) t) :
    Visit x (t-6) (position rs.length) (select op c rs) r := by
  have g (i : Int) (v : position rs.length-2≤i) : cell x t i=cell x 0 i := by
    rw [same,start]
    exact cycle _ v
  have b : Fits x t 17 (bits 17 (panel op c)) := by
    intro j k
    rw [length] at k
    rw [g _ (by unfold position;omega)]
    have z := h.controller (17-1-j)
    rw [show (0:Int)+↑(17-1-j:Nat)=17-1-↑j by omega] at z
    simpa only [bits,List.getElem_ofFn] using z
  have a := path b l
  rw [length,show (17:Int)-↑(17:Nat)=0 by decide,empty h] at a
  have v : Fits x t 0 (tape rs ++ (tile r.entry).take 19) := by
    intro i k
    rw [g _ (by rw [widthAt] at k;unfold position;omega)]
    exact (trim h).payload i k
  have z := deliver v.head l a
  have q := h.payload
  rw [cut] at q
  have s := seen (r:=r) q.rest.head v.rest z l
  rw [show 0-↑(tape rs).length-17=position rs.length by rw [tapeLength,position];omega] at s
  exact s

theorem earlyLarge (m i : Nat) : 256≤256*4^(10+22*i)*(m+1) := by
  have z := Nat.mul_le_mul_left 256 (show 1≤4^(10+22*i) from Nat.pow_pos (by decide))
  rw [Nat.mul_one] at z
  exact Nat.le_trans z (Nat.le_mul_of_pos_right _ (Nat.succ_pos m))

theorem earlyRead (h : Installed x op c (tape (rs++r::ss))) (m : Nat) :
    Visit x (early m rs.length) (position rs.length) (select op c rs) r := by
  apply atReturn h (Nat.le_trans (by decide) (earlyLarge m _))
  intro j l
  exact ((clock h).blocks (by decide) (10+22*rs.length)).times (m+1) j
    (by unfold position at l;omega)

theorem earlyLater (m i : Nat) : early m i+1<early m (i+1) := by
  have h := earlyLarge m i
  have g := Nat.mul_le_mul_left (256*4^(10+22*i)*(m+1)) (by decide : 2≤4^22)
  rw [early,early,show 10+22*(i+1)=10+22*i+22 by omega,Nat.pow_add 4 (10+22*i) 22,
    ←Nat.mul_assoc,Nat.mul_right_comm _ (4^22)]
  omega

theorem sooner (m i : Nat) : early m i+1<stamp m i := by
  have h := earlyLarge m i
  have a : 2^(29+66*i)=4^(10+22*i)*2^(9+22*i) := by
    rw [show (4:Nat)=2^2 by decide,←Nat.pow_mul,←Nat.pow_add,
      show 2*(10+22*i)+(9+22*i)=29+66*i by omega]
  have v := Nat.pow_le_pow_right (by decide : 2>0) (show 1≤9+22*i by omega)
  have g := Nat.mul_le_mul_left (256*4^(10+22*i)*(m+1)) v
  rw [early,stamp,date,a,←Nat.mul_assoc,Nat.mul_right_comm _ (2^(9+22*i))]
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return
