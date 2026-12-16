import Rule30.CompassQueueFlareResendRisePath

/-! Recognize the next resting entrance or a stationary shield from the table. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise

open Center (word_bit)
open Center.Reverse (word short)
open Center.Masks (full pre zeroes repeatBlock pre_step repeat_bit zeroes_bit full_bit)
open Port (Rest Waiting doubleLow firstDouble)
set_option Elab.async false
variable {x : Row} {a : Int} {j k n t u : Nat}

theorem grow {p c r : Int} {z : Nat} (w : Base x a p)
    (f : word x a j=z) (d : a+↑j=c)
    (e : p+↑j=r ∨ (p+↑j)%143=r%143)
    (u : ∀ i : Fin j,z.testBit i.val=bit (p+↑i.val)) : Base x c r := by
  intro i hi
  by_cases l : i<a
  · rw [w i l]
    exact same (by omega)
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=a+↑k := ⟨(i-a).toNat,by omega⟩
  have v : k<j := by omega
  rw [←word_bit x a v,f]
  exact (u ⟨k,v⟩).trans (same (by dsimp;omega))

set_option exponentiation.threshold 16384 in
theorem upperMatch (w : Stage x a t) (p : t%11=7)
    (m : ok x a upper) : Rest x (a+13) := by
  rw [Stage,p] at w
  have f : word x (a+5) 2=1 := by
    rw [←Port.shrink x (a+5) 11 2 (by decide)]
    exact pureCheck _ w.2
  have g : Base x (a+7) (54+39*7) := grow w.1 f (by omega) (by decide) (by decide +kernel)
  rw [ok,upper,repeat_bit,Port.shrink x (a+7) 19 15 (by decide),
    Bool.and_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,decide_eq_true_eq] at m
  have q : word x (a+7) 15=0x1e0e := by omega
  have y : word x (a+7) 6=14 := by
    rw [←Port.shrink x (a+7) 15 6 (by decide),q]
  refine ⟨grow g y (by omega) (by decide) (by decide +kernel),?_⟩
  have z : word x (a+7) 15/2/2/2/2/2/2=120 := by rw [q]
  simp only [Center.Reverse.tail] at z
  rw [show a+7+1+1+1+1+1+1=a+13 by omega] at z
  exact z

private theorem blockCheck (k : Nat) (q : block.testBit k=true) :
    k%8=4 ∧ (shield 10).testBit (k/8)=true := by
  simp only [block,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at q
  rcases q with h|h|h|h|h|h|h|h|h|h <;> subst k <;> decide +kernel

theorem protectedMatch (w : Stage x (site n) t) (p : t%11=9)
    (m : ok x (site n) cover) : Rounds.Protected x (n+1) 10 := by
  rw [Stage,p] at w
  have f : word x (site n+5) 2=2 := by
    rw [←Port.shrink _ _ 11 2 (by decide)]
    exact pureStop _ w.2
  have g : Base x (site n+7) (54+39*9) := grow w.1 f (by omega) (by decide) (by decide +kernel)
  rw [ok,cover,repeat_bit,Port.shrink _ _ _ 12 (by decide),Bool.and_eq_true] at m
  obtain ⟨y,v⟩ := blockCheck _ m.2
  rw [show 8=2^3 by decide,Port.shrink _ _ _ 3 (by decide)] at y
  have z : word x (site n+7) 12/8=word x (site n+10) 9 := by
    rw [show word x (site n+7) 12/8=word x (site n+7) 12/2/2/2 by omega]
    simp only [Center.Reverse.tail]
    rw [show site n+7+1+1+1=site n+10 by omega]
  rw [z] at v
  rw [Rounds.Protected,show gate (n+1)=site n+10 by unfold gate site;omega]
  exact ⟨grow g y (by omega) (by decide) (by decide +kernel),v⟩

theorem stopMatch (w : Stage x (site n) t) (p : t%11=9)
    (m : ok x (site n) stop) :
    x (site n+9)=false ∨ Rounds.Protected x (n+1) 10 := by
  rw [ok,stop,Nat.testBit_or,Bool.or_eq_true] at m
  rcases m with m|m
  · rw [zeroes_bit (by decide) (short ..),word_bit _ _ (by decide),
      show site n+7+↑(2:Nat)=site n+9 by omega,Bool.not_eq_true'] at m
    exact .inl m
  exact .inr (protectedMatch w p m)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Rise
