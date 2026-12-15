import Rule30.ForwardLoomBalanceCheck

/-! Apply the inverse check to the same ordinary orbit as the
pulse, using only the two upper bits until the deadline. -/
namespace Rule30.ForwardLoom.Balance
open HiddenTile
open Scale (detector mark)
open Rigidity (read)
open Ruler (frame)
set_option exponentiation.threshold 1500

private theorem pairWord {x : Row} {j : Int} {q t m : Nat}
    (u : q<4) (h : Strip (frame x t) (j+↑m) 2 q) :
    read x j t (m+2)=read x j t m+2^m*q := by
  have z : read x j t (m+2)/2^m=q := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases l : i<2
    · rw [←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Rigidity.read,
        Center.word_bit _ _ (by omega),show j+↑(m+i:Nat)=j+↑m+↑i by omega,h _ l]
    have a : read x j t (m+2)/2^m<2^2 := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [Nat.mul_comm,←Nat.pow_add]
      exact Rigidity.small ..
    have b : 2^2≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a b),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u b)]
  have f := Nat.mod_add_div (read x j t (m+2)) (2^m)
  rw [Rigidity.crop _ _ _ (by omega),z] at f
  exact f.symm

def entry (x : Row) (T d : Nat) :=
  read x (-↑T-1223) (T+612-d) 1223

variable {x : Row} {T : Nat}

theorem empty (h : Open (run x (T+612))) : entry x T 0=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  by_cases g : i<1223
  · rw [entry,Rigidity.read,Center.word_bit _ _ g,frame,Nat.sub_zero,h _ (by omega),
      back,if_neg (by omega),decide_eq_false (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Rigidity.small ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def Wait (x : Row) (T : Nat) :=
  ∀d<635,Strip (frame x (T+612-(d+1))) (-↑T) 2 (roof (d+1))

set_option exponentiation.threshold 1500 in
theorem next (a : 23≤T) (h : Wait x T) {d : Nat} (l : d<635) :
    push (entry x T (d+1)) (d+1)=entry x T d := by
  have g : Strip (frame x (T+612-(d+1))) (-↑T-1223+↑(1223:Nat)) 2 (roof (d+1)) := by
    rw [show -↑T-1223+↑(1223:Nat)= -↑T by omega]
    exact h _ l
  have b : roof (d+1)<4 := Nat.mod_lt _ (by decide)
  rw [entry,entry,show T+612-d=T+612-(d+1)+1 by omega,
    Rigidity.later,pairWord b g]
  rfl

private theorem overlap {d t : Nat} (l : d≤635) (u : t+d=T+612)
    (g : detector.fires (run x t)) :
    entry x T d>>>(547+d)%2^40=mark%2^40 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases e : i<40
  · rw [Nat.testBit_shiftRight,entry,show T+612-d=t by omega,Rigidity.read,
      Center.word_bit _ _ (by omega),
      show -↑T-1223+↑(547+d+i:Nat)= -64-↑t+↑i by omega,
      (Scale.fires x t).mp g _ (by omega)]
  simp [e]

theorem before (a : 23≤T) (w : Wait x T) (h : Open (run x (T+612)))
    {t : Nat} (v : T≤t+23) (u : t<T+612) : ¬detector.fires (run x t) := by
  have p := (complete (entry x T) (empty h) (fun _ => Rigidity.small ..)
    (fun _ g => next a w g) checked).2 (T+612-t) (by omega) (by omega)
  exact fun f => p (overlap (by omega) (by omega) f)

end Rule30.ForwardLoom.Balance
