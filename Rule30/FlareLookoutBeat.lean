import Rule30.FlareLookoutSwitch
import Rule30.CenterMasks

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
open Center.Reverse (word short crop)
open Center (word_bit)
set_option Elab.async false

open Center.Masks (zeroes zeroes_bit)

def pulse (t : Nat) := (0x747:Nat).testBit (t%11)

private theorem timing : ∀ b : Bool, ∀ i : Fin 11, (b=false ∨ i.val≤5) →
    route b i.val &&& zeroes 11 5 =
      if b && decide (i.val=5) || pulse i.val then 0 else route b i.val := by
  decide +kernel

variable {x : Row} {t k : Nat}

theorem beat (h : Ready x) (l : t<11) (g : choose x=false ∨ t≤5) :
    run x t 108 = ((choose x && decide (t=5)) || pulse t) := by
  have a := timing (choose x) ⟨t,l⟩ g
  dsimp only at a
  have v := congrArg (fun z : Nat => z.testBit (word (run x t) 103 11)) a
  dsimp only at v
  rw [Nat.testBit_and,(through h (Nat.le_of_lt l)).2, Bool.true_and,
    zeroes_bit (by decide) (short _ _ _),word_bit _ _ (by decide)] at v
  split at v
  next e =>
    rw [e]
    rw [Nat.zero_testBit] at v
    change (!run x t 108) = _ at v
    cases z : run x t 108 <;> simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false]
  next e =>
    rw [(through h (Nat.le_of_lt l)).2] at v
    rw [Bool.eq_false_iff.mpr e]
    change (!run x t 108) = _ at v
    cases z : run x t 108 <;> simp_all only [Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false]

theorem regular (h : Ready x) (g : waiting x k) (l : t<11*k+5) :
    run x t 108=pulse t := by
  have a : waiting x (t/11) := fun j b => g j (by omega)
  have c : choose (run x (11*(t/11)))=false ∨ t%11<5 := by
    by_cases u : t%11<5
    · exact Or.inr u
    exact Or.inl (Bool.eq_false_iff.mpr (fun e =>
      g (t/11) (by omega) ((when h a).mpr e)))
  have v := beat (again h a) (t:=t%11) (by omega)
    (c.imp_right Nat.le_of_lt)
  rw [←run_add,Nat.div_add_mod] at v
  have e : pulse (t%11)=pulse t := by simp [pulse]
  rcases c with u|u
  · simpa only [u,Bool.false_and,Bool.false_or,e] using v
  simpa [show t%11≠5 by omega,e] using v

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Lookout
