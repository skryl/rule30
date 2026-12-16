import Rule30.CopperGuardHarborMoving

/-! Diagnostic writes at the fifth return. Every branch agrees
with the actual snapshot off the four literal data positions, and
continues executing the same moving program indefinitely. -/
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
namespace Trial

open Rotor.Front.Pair.Compass.Four
open Counter (key)
open Ruler (frame)

variable {v : State} {i : Int} {d b c : Bool}


theorem actual (j : Nat) :
    received.testBit (2598+j)=layout key arrived j := by
  have e := fifth j
  change run (start false) 2560 (2599+↑j)=_ at e
  rwa [synchronized,row,show (2599:Int)+↑j=1+↑(2598+j:Nat) by omega,Quick.Decade.east] at e

theorem switch (d b a c : Bool) :
    Mounted (branch d b a c) 2599 ⟨d,b,a,c⟩ := by
  intro j
  change branch d b a c (2599+↑j)=_
  rw [branch,row,show (2599:Int)+↑j=1+↑(2598+j:Nat) by omega,Quick.Decade.east,
    install,Nat.testBit_xor,actual,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
    show 2598+j-2598=j by omega]
  by_cases u : j<6
  · exact (show ∀d b a c : Bool,∀j : Fin 6,
      (layout key arrived j.val ^^ (change d b a c).testBit j.val)=layout key ⟨d,b,a,c⟩ j.val
      by decide +kernel) d b a c ⟨j,u⟩
  have l : change d b a c<2^6 :=
    (show ∀d b a c : Bool,change d b a c<2^6 by decide +kernel) _ _ _ _
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l
    (Nat.pow_le_pow_right (by decide) (show 6≤j by omega))),Bool.xor_false,show j=j-6+6 by omega]
  rfl

theorem replacement (d b a c : Bool) (i : Int) :
    branch d b a c i=
      if i=2604 then d else if i=2603 then b else if i=2600 then a else if i=2599 then c
      else run (start false) 2560 i := by
  by_cases l : i<2599
  · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),synchronized]
    by_cases u : i≤0
    · simp only [branch,row,packed,if_pos u]
    simp only [branch,row,packed,if_neg u,install,Nat.testBit_xor,Nat.testBit_shiftLeft,
      decide_eq_false (show ¬2598≤(i-1).toNat by omega),Bool.false_and,Bool.xor_false]
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=2599+↑j := ⟨(i-2599).toNat,by omega⟩
  have f := switch d b a c j
  have g := fifth j
  change branch d b a c (2599+↑j)=_ at f
  change run (start false) 2560 (2599+↑j)=_ at g
  rw [f,g]
  by_cases q : j<6
  · have e : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show j=j-6+6 by omega]
  rfl

theorem unchanged : branch true false false false=run (start false) 2560 := by
  rw [synchronized,branch,install,show change true false false false=0 by decide]
  simp

theorem bitB (i : Int) : branch true true false false i=
    if i=2603 then !run (start false) 2560 i else run (start false) 2560 i := by
  have m := congrFun unchanged i
  rw [replacement] at m
  rw [replacement]
  by_cases q : i=2603
  · subst i
    rw [if_neg (by decide),if_pos rfl,if_pos rfl]
    have e : run (start false) 2560 2603=false := fifth.readout.2.1
    rw [e];rfl
  simp only [if_neg q] at m ⊢
  exact m

theorem bitD (i : Int) : branch false false false false i=
    if i=2604 then !run (start false) 2560 i else run (start false) 2560 i := by
  have m := congrFun unchanged i
  rw [replacement] at m
  rw [replacement]
  by_cases q : i=2604
  · subst i
    rw [if_pos rfl,if_pos rfl]
    have e : run (start false) 2560 2604=true := fifth.readout.1
    rw [e];rfl
  simp only [if_neg q] at m ⊢
  exact m


end Trial

end Rule30.Copper.GuardHarbor
