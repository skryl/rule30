import Rule30.CopperGuardForkSource

/-!
The two launch ages differ by exactly the initial calibration
gap, despite the extra complete read and copy on one branch.
The schedule uses just the tape, the program and arithmetic.
-/
namespace Rule30.Copper.GuardFork
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue.Binary (age body)

variable (p : Program) (w : Word)

def stamp (b : Bool) := Queue.Binary.elapsed (program p) (input p w b)
def delay := age (index p w) (output p w false)-age 0 (input p w false)

theorem gap :
    age 0 (input p w true)=age 0 (input p w false)+2^(index p w+1) := by
  have h := (length p w).1
  have l : (input p w false).length<index p w := by rw [h,index];unfold cycle;omega
  have g : index p w-(input p w false).length=cycle p w := by rw [h,index];omega
  have a : input p w true=GuardMeet.extension (input p w false) (index p w) := by
    rw [GuardMeet.extension,g]
    simp [input,extra,zeros]
  rw [a,age,age,GuardMeet.growth _ l,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.one_mul]
  omega

theorem outputGap :
    age (index p w) (output p w true)=age (index p w) (output p w false)+2^(index p w+1) := by
  rw [age,age,Nat.pow_succ,←Nat.mul_add]
  congr 1
  simp only [output,flag,List.cons_append,body,Bool.toNat_true,Bool.toNat_false]
  omega

theorem sync (b : Bool) : stamp p w b (index p w)=delay p w := by
  change age _ (current p w b (index p w)).tape-age 0 (input p w b)=_
  rw [generated]
  change age _ (output p w b)-age 0 (input p w b)=_
  cases b
  · rfl
  rw [outputGap,gap,Nat.add_sub_add_right]
  rfl

theorem launch (b : Bool) :
    age 0 (input p w b)+delay p w=age (index p w) (output p w b) := by
  have e := GuardMarch.clock
  let c := {e with E:=age 0 (input p w b)}
  have z := (Queue.Binary.reaches (c:=c) (k:=index p w) (w:=input p w b)
    (p:=program p) rfl (fun j l => ready p w b j (by omega))).2.1
  change age 0 (input p w b)+stamp p w b (index p w)=
    age (index p w) (current p w b (index p w)).tape at z
  rw [sync,generated] at z
  exact z

end Rule30.Copper.GuardFork
