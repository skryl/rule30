import Rule30.HiddenTile
import Rule30.CenterGap
import Rule30.RecurrentRun

/-! A single marked hidden tile. The 27-site instantaneous detector
recognizes exactly one position at every tick, without a clock or
any latch to suppress later matches. -/
namespace Rule30.Penta.Mirror.Roll
set_option Elab.async false
set_option maxRecDepth 4096


open HiddenTile Plan.Packed Center.Reverse

def tags : List Nat :=
  [17427037,20396759,29631257,35346743,37280283,39673467,47680975,
   51998985,68591350,86534712,93628392,94807444,97457634,98738628,
   108780566,116807078,132703528]

def lit (z : Row) (i : Int) := tags.contains (word z i 27)
def packed (a b : Bool) (t r : Nat) :=
  (join 1 26 (clock a t) (clock b t) >>> r)%2^27

set_option maxHeartbeats 3000000 in
theorem table (a b : Bool) (t : Fin 17) (r : Fin 26) :
    tags.contains (packed a b t.val r.val) =
      (!a && b && decide (r.val=25)) := by
  decide +revert +kernel

theorem capture (f : Int → Bool) (t : Nat) (i : Int) :
    word (braid f t) i 27=packed (f (i/26)) (f (i/26+1)) t (i%26).toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<27
  · rw [Center.word_bit _ _ h,packed,Nat.testBit_mod_two_pow,decide_eq_true h,
      Bool.true_and,Nat.testBit_shiftRight,braid,lane]
    by_cases v : (i%26).toNat+j<26
    · have e := join_left (L:=1) (j:=0) (x:=clock (f (i/26)) t)
        (y:=clock (f (i/26+1)) t) (by decide) v
      simp only [bit,Nat.one_mul,Nat.add_zero] at e
      rw [e,show (i+(j:Int))/26=i/26 by omega,
        show ((i+(j:Int))%26).toNat=(i%26).toNat+j by omega]
    have e := join_right (L:=1) (j:=0) (x:=clock (f (i/26)) t)
      (y:=clock (f (i/26+1)) t) (Nat.le_of_not_gt v)
    simp only [bit,Nat.one_mul,Nat.add_zero] at e
    rw [e,show (i+(j:Int))/26=i/26+1 by omega,
      show ((i+(j:Int))%26).toNat=(i%26).toNat+j-26 by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _)
    (Nat.pow_le_pow_right (by decide) (by omega))),packed,Nat.testBit_mod_two_pow]
  simp [h]

theorem mark (f : Int → Bool) (t : Nat) (i : Int) :
    lit (braid f t) i=true ↔
      f (i/26)=false ∧ f (i/26+1)=true ∧ i%26=25 := by
  have e := table (f (i/26)) (f (i/26+1)) ⟨t%17,by omega⟩ ⟨(i%26).toNat,by omega⟩
  simp only [packed,clock_mod] at e
  rw [lit,capture,packed,e]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  rw [and_assoc,show (i%26).toNat=25 ↔ i%26=25 by omega]

end Rule30.Penta.Mirror.Roll
