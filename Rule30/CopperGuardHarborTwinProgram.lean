import Rule30.CopperGuardHarborTwinCheck

/-! The same moving program restores itself on both inputs
and on both single-cell diagnostics. B initially lives at 63.
At the fifth return C at 2619 has the value of B. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Twin

open Rotor.Front.Pair.Compass.Four
open Counter (key)
open Trial (Mounted)


def entry (b : Bool) : State := ⟨true,b,false,false⟩
def latch (b c : Bool) : State := ⟨false,b,b,c⟩

private theorem correct (b : Bool) (j : Nat) :
    (program b).testBit j=layout key (entry b) j := by
  by_cases m : j<6
  · exact (show ∀b : Bool,∀j : Fin 6,
      (program b).testBit j.val=layout key (entry b) j.val by decide +kernel) b ⟨j,m⟩
  have e := Signed.ready j
  rw [Signed.base,Int.add_comm,row,Quick.Decade.east] at e
  have u : program b=Signed.literal ^^^ (if b then (19:Nat) else 3) := by
    cases b <;> decide +kernel
  have l : (if b then (19:Nat) else 3)<2^6 := by cases b <;> decide
  have r := Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le l (Nat.pow_le_pow_right (by decide) (show 6≤j by omega)))
  rw [u,Nat.testBit_xor,r,Bool.xor_false,e,show j=j-6+6 by omega]
  rfl

theorem loaded (b : Bool) : Mounted (start b) 59 (entry b) := by
  intro j
  change start b (59+↑j)=_
  have m : (0x3e13341f35fb173:Nat).testBit (58+j)=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x3e13341f35fb173<2^58 by decide)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [start,row,show (59:Int)+↑j=1+↑(58+j:Nat) by omega,Quick.Decade.east,
    seed,Nat.testBit_or,m,Bool.false_or,Nat.testBit_shiftLeft,decide_eq_true (by omega),
    Bool.true_and,show 58+j-58=j by omega,correct]

theorem raw (b : Bool) (i : Int) :
    start b i=if i=63 then b else start false i := by
  by_cases m : i≤0
  · rw [if_neg (by omega)]
    simp only [start,row,packed,if_pos m]
  by_cases l : i<59
  · rw [if_neg (by omega)]
    simp only [start,row,packed,if_neg m,seed,Nat.testBit_or,Nat.testBit_shiftLeft,
      decide_eq_false (show ¬58≤(i-1).toNat by omega),Bool.false_and]
  have f (u : Bool) : start u i=layout key (entry u) (i-59).toNat := by
    simpa only [show 59+↑(i-59).toNat=i by omega] using loaded u (i-59).toNat
  rw [f,f]
  by_cases u : i<65
  · have r : i=59 ∨ i=60 ∨ i=61 ∨ i=62 ∨ i=63 ∨ i=64 := by omega
    rcases r with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [if_neg (by omega),show (i-59).toNat=(i-59).toNat-6+6 by omega]
  rfl

theorem moving (b : Bool) (k : Nat) :
    Mounted (run (start b) (512*k)) (59+↑(512*k:Nat)) (orbit key (entry b) k) :=
  (loaded b).forever k

theorem fifth (b : Bool) : Mounted (run (start b) 2560) 2619 (latch b b) := by
  have v := moving b 5
  rw [show orbit key (entry b) 5=latch b b by cases b <;> decide +kernel] at v
  exact v

theorem generated (b : Bool) :
    start b 59=false ∧ start b 63=b ∧ run (start b) 2560 2619=b :=
  ⟨(loaded b).readout.2.2.2,(loaded b).readout.2.1,(fifth b).readout.2.2.2⟩

theorem ordinary (b : Bool) : branch b b=run (start b) 2560 := by
  rw [branch,payload,if_pos rfl,Nat.xor_zero]
  exact (Quick.Decade.full (valid (survived b).1) 256).symm

set_option exponentiation.threshold 4096 in
theorem written (b c : Bool) (i : Int) :
    branch b c i=if i=2619 then c else run (start b) 2560 i := by
  by_cases u : b=c
  · subst c
    rw [ordinary]
    split
    · next v => rw [v];exact (generated b).2.2
    rfl
  have m : run (start b) 2560=row (stored b) :=
    Quick.Decade.full (valid (survived b).1) 256
  rw [branch,payload,if_neg u,m]
  by_cases w : i≤0
  · rw [if_neg (by omega)]
    simp only [row,packed,if_pos w]
  rw [row,packed,if_neg w,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases q : i=2619
  · subst i
    rw [if_pos rfl,decide_eq_true (by decide),Bool.xor_true]
    have e := (generated b).2.2
    rw [m,row,packed,if_neg (by decide)] at e
    rw [e]
    exact (show ∀d c : Bool,d≠c → (!d)=c by decide) _ _ u
  rw [if_neg q,row,packed,if_neg w,decide_eq_false (by omega),Bool.xor_false]

theorem resumed (b c : Bool) : Mounted (branch b c) 2619 (latch b c) := by
  intro j
  change branch b c (2619+↑j)=_
  rw [written]
  cases j with
  | zero => rfl
  | succ j =>
    rw [if_neg (by omega),show run (start b) 2560 (2619+↑(j+1:Nat))=_ from fifth b (j+1)]
    have e : ∀v : Nat,layout key (latch b b) (v+1)=layout key (latch b c) (v+1) := by
      rintro (_|_|_|_|_|v) <;> rfl
    exact e _

theorem continuing (b c : Bool) (k : Nat) :
    Mounted (run (branch b c) (512*k)) (2619+↑(512*k:Nat)) (orbit key (latch b c) k) :=
  (resumed b c).forever k


end Twin

end Rule30.Copper.GuardHarbor
