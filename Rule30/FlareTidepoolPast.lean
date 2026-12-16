import Rule30.FlareTidepool

/-! The signal at site 6 can change across inputs at four phases.
When one of these phases is selected, both rays needed for the
western receiver have identical histories on every input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a i : Int} {b : Bool} {t u n m k : Nat}

open Center.Masks (repeatBlock repeat_bit zeroes zeroes_bit)

private theorem allChecks : ∀j : Fin 11,
    (mask j.val &&& repeatBlock 64 (2^(low j.val)) 5)=mask j.val ∧
    ((mask j.val &&& zeroes 11 6)=mask j.val ∨
     j.val%11=2 ∨ j.val%11=4 ∨ j.val%11=6 ∨ j.val%11=8 ∨ j.val%11=10) := by
  decide +kernel

private theorem prefixMask (j : Fin 11) (v : Fin 2048) (g : (mask j.val).testBit v.val=true) :
    v.val%64=low j.val ∧ (v.val.testBit 6=true → Opens j.val ∨ j.val%11=10) := by
  have a := congrArg (fun n => Nat.testBit n v.val) (allChecks j).1
  dsimp only at a
  rw [Nat.testBit_and,g,repeat_bit,Nat.testBit_two_pow] at a
  constructor
  · symm; simpa [v.isLt] using a
  intro h
  rcases (allChecks j).2 with b|e
  · have c := congrArg (fun n => Nat.testBit n v.val) b
    dsimp only at c
    rw [Nat.testBit_and,g,zeroes_bit (by decide) v.isLt,h] at c
    contradiction
  unfold Opens;omega

theorem prefixWord (h : Pool x) (t : Nat) :
    wrd (run x t) 0 11%64=low (t%11) ∧ (run x t 6=true → Opens t ∨ t%11=10) := by
  have g := prefixMask ⟨t%11,by omega⟩ ⟨_,short (run x t) 0 11⟩ (follow h t).2
  dsimp only at g
  rw [word_bit _ _ (show 6<11 by decide)] at g
  exact ⟨g.1,fun e => by simpa [Opens] using g.2 e⟩

theorem protectedSites (h : Pool x) (k : Pool y) (t : Nat) (i : Int) (l : i<6) :
    run x t i=run y t i := by
  by_cases z : i<0
  · exact ((follow h t).1 i z).trans (((follow k t).1 i z).symm)
  have m : i.toNat<6 := by omega
  have g := congrArg (fun r : Nat => r.testBit i.toNat)
    ((prefixWord h t).1.trans (prefixWord k t).1.symm)
  change (_%2^6).testBit i.toNat=(_%2^6).testBit i.toNat at g
  simp only [Nat.testBit_mod_two_pow,decide_eq_true m,Bool.true_and,
    word_bit _ _ (show i.toNat<11 by omega),Int.zero_add,Int.toNat_of_nonneg (by omega : 0≤i)] at g
  exact g

private theorem allHigh : mask 10 &&& zeroes 11 6=0 := by decide +kernel

theorem held (h : Pool x) (e : t%11=10) : run x t 6=true := by
  have g := (follow h t).2
  rw [e] at g
  have c := congrArg (fun n => Nat.testBit n (wrd (run x t) 0 11)) allHigh
  dsimp only at c
  rw [Nat.testBit_and,g,zeroes_bit (by decide) (short (run x t) 0 11),
    word_bit _ _ (show 6<11 by decide)] at c
  simpa using c

theorem nonopening (h : Pool x) (l : ¬Opens t) : run x t 6=decide (t%11=10) := by
  by_cases b : t%11=10
  · rw [held h b,decide_eq_true b]
  rw [decide_eq_false b]
  exact Bool.eq_false_iff.mpr fun e => b (((prefixWord h t).2 e).resolve_left l)

theorem absent (h : Pool x) (l : Opens (t+1)) : run x t 6=false :=
  Bool.eq_false_iff.mpr fun e => by have := (prefixWord h t).2 e; unfold Opens at *; omega

theorem past (h : Pool x) (k : Pool y) (l : Opens t)
    (u : Nat) (e : u<t) (i : Int) (z : i≤6-↑t+↑u+1) :
    run x u i=run y u i := by
  by_cases a : i<6
  · exact protectedSites h k u i a
  have g : Opens (u+1) := by unfold Opens at *;omega
  rw [show i=6 by omega,absent h g,absent k g]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
