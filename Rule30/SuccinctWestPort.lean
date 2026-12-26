import Rule30.SuccinctWestSharp
import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogic

/-! Mode 5 has a smaller invariant than its whole returning
strip. Its output remains high even as the other seven gate
pins evolve. Only two eastern bits are required initially. -/
namespace Rule30.Succinct.West.Wave.Port
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Command Logic Barrier Plan.Packed
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000
attribute [local irreducible] Rule30.run

def five : Op := ⟨2,true⟩
def mask := 0xa222a2222222a222a22222222222a222a222222222222222a22222222222a222

theorem stable : check five mask mask=ones side := by decide +kernel
theorem starts : ∀v : Fin 256,v.val%4=1 → mask.testBit v.val=true := by decide +kernel
theorem high : ∀v : Fin 256,mask.testBit v.val=true → v.val.testBit 0=true := by decide +kernel

variable {x y : Row} {o : Int} {a : Nat}

theorem clipped (y : Row) (o : Int) {n m : Nat} (l : n≤m) :
    word y o m%2^n=word y o n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,word,word,pack_bit,pack_bit]
  by_cases h : i<n
  · simp [h,show i<m by omega]
  simp [h]

theorem byte {c : Op} (h : word y (o-9) 9=token c) :
    word (run y 8) (o-1) 16%256=transfer c (word y o 16)%256 := by
  have cone1 (j : Nat) (l : j<25) :
      (join 1 9 (token c) (word y o 16)).testBit j=y (o-9+↑j) := by
    by_cases p : j<9
    · have b := join_left (L:=1) (j:=0) (x:=token c) (y:=word y o 16) (by decide) p
      simp only [bit,Nat.one_mul,Nat.add_zero] at b
      rw [b,←h,takeWord _ _ _ _ p]
    have b := join_right (L:=1) (j:=0) (x:=token c) (y:=word y o 16) (show 9≤j by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero] at b
    rw [b,takeWord _ _ _ _ (by omega),show o+↑(j-9:Nat)=o-9+↑j by omega]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 256=2^8 by decide,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : i<8
  · rw [takeWord _ _ _ _ (by omega),transfer,clock _ _ _ _ cone1 8 i (by omega),
      show o-9+↑i+↑(8:Nat)=o-1+↑i by omega]
  simp [l]

theorem read (g : ribbon a x 0) (h : ribbon a y o) :
    word y (o-9) 9=word x (-9) 9 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [word,pack_bit]
  by_cases p : i<9
  · rw [show o-9+↑i=o-67*↑(0:Nat)-67+↑(58+i:Nat) by omega,h _ _ (by omega),
      show (-9:Int)+↑i=0-67*↑(0:Nat)-67+↑(58+i:Nat) by omega,g _ _ (by omega)]
  simp [p]

def Bright (y : Row) (o : Int) := accepts mask (word y o 16)=true

theorem start (e : word y o 2=1) : Bright y o := by
  refine starts ⟨word y o 16%256,Nat.mod_lt _ (by decide)⟩ ?_
  change word y o 16%256%4=1
  rw [Nat.mod_mod_of_dvd _ (by decide : 4∣256)]
  exact (clipped y o (n:=2) (by decide)).trans e

theorem signal (b : Bright y o) : y o=true := by
  have z := high ⟨word y o 16%256,Nat.mod_lt _ (by decide)⟩ b
  change (word y o 16%256).testBit 0=true at z
  rw [show 256=2^8 by decide,Nat.testBit_mod_two_pow,takeWord _ _ _ _ (by decide)] at z
  simpa using z

theorem holds (p : test a) (g : ribbon a x 0) (h : carries x five)
    (k : ribbon a y 0) (b : Bright y 0) (n : Nat) :
    run y (8*n) (-↑n)=true := by
  have live : Bright (run y (8*n)) (0-↑n) := by
    induction n with
    | zero => simpa [Rule30.run] using b
    | succ n ih =>
      have r := (read g (forever p k n)).trans h
      rw [Nat.mul_succ,run_add,show (0:Int)-↑(n+1:Nat)=0-↑n-1 by omega]
      unfold Bright accepts
      rw [byte r]
      exact transition stable ih
  simpa using signal live

end Rule30.Succinct.West.Wave.Port
