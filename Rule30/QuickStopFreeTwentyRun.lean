import Rule30.QuickStopFreeTwentyWest

/-! Between the observed site and the site 2 drive the
packed update is the usual local Rule 30 equation. -/
namespace Rule30.Quick.Stop.Free.Port.Lag20

variable {x : Row} {u i j t : Nat}

set_option exponentiation.threshold 170000

private theorem inside (l : i<width) (m : j≤18) :
    interior.testBit (width*j+i)=decide (0<j ∧ j<18) := by
  have y : i<9072 := l
  rw [interior,Nat.testBit_xor,allBits,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_one]
  unfold width
  by_cases b : j=0
  · rw [decide_eq_true (by omega),decide_eq_true (by omega),decide_eq_false (by omega)];rfl
  by_cases c : j=18
  · rw [decide_eq_false (by omega),decide_eq_false (by omega),decide_eq_false (by omega)];rfl
  rw [decide_eq_true (by omega),decide_eq_false (by omega),decide_eq_true (by omega)];rfl

private theorem endForm (t j : Nat) (l : i<width) (m : j≤18) :
    (lamp ((0x7fa:Nat).testBit (t%11)) <<< (18*width)).testBit (width*j+i)=
    (if j=18 then (0x7fa:Nat).testBit (t%11) else false) := by
  have v : i<9072 := l
  rw [Nat.testBit_shiftLeft]
  by_cases b : j=18
  · subst j
    rw [if_pos rfl,decide_eq_true (by unfold width;omega),Bool.true_and,
      show width*18+i-18*width=i by unfold width;omega,light l]
  rw [if_neg b,decide_eq_false (by unfold width;omega),Bool.false_and]

private theorem top (u t : Nat) (l : i<width) :
    (cell u t 18).testBit i=(0x7fa:Nat).testBit (t%11) := by
  rw [get _ _ _ l]
  have d : width≤width*18+i := by unfold width;omega
  cases t with
  | zero =>
    rw [row,base,Nat.testBit_or,
      gathered (fun k => column u k &&& allBits) (fun _ => limited _) l,
      if_neg (by decide),Bool.false_or]
    exact endForm 0 18 l (Nat.le_refl _)
  | succ t =>
    rw [row,Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,
      inside l (Nat.le_refl _),decide_eq_false (by omega),Bool.and_false,
      periodic,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bound u ((t+1)%11) (by decide : 0<3))
        (Nat.pow_le_pow_right (by decide) d)),Bool.false_or,Bool.false_or]
    exact endForm (t+1) 18 l (Nat.le_refl _)

private theorem right (u t : Nat) (l : i<width) :
    (cell u (t+1) 0).testBit i=(periodic u (t+1)).testBit i := by
  rw [get _ _ _ l,row,Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,
    inside l (by decide),decide_eq_false (by omega),Bool.and_false,Bool.false_or,
    endForm (t+1) 0 l (by decide),if_neg (by decide),Bool.or_false,Nat.mul_zero,Nat.zero_add]

private theorem mid (u t : Nat) (l : i<width) (m : 0<j) (b : j<18) :
    (cell u (t+1) j).testBit i=((cell u t (j+1)).testBit i ^^
      ((cell u t j).testBit i || (cell u t (j-1)).testBit i)) := by
  have d : width≤width*j+i := by unfold width;omega
  have p : (periodic u (t+1)).testBit (width*j+i)=false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bound u ((t+1)%11) (by decide : 0<3))
      (Nat.pow_le_pow_right (by decide) d))
  rw [get _ _ _ l,get _ _ _ l,get _ _ _ l,get _ _ _ l,row,
    Nat.testBit_or,Nat.testBit_or,Nat.testBit_and,
    inside l (by omega),decide_eq_true ⟨m,b⟩,Bool.and_true,p,Bool.or_false,
    endForm (t+1) _ l (by omega),if_neg (by omega),Bool.or_false,
    Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    decide_eq_true d,Bool.true_and,show width*j+i-width=width*(j-1)+i by unfold width;omega,
    show width+(width*j+i)=width*(j+1)+i by unfold width;omega]

def Drive (x : Row) := ∀ t<48,run x t 2=(0x7fa:Nat).testBit (t%11)

theorem replay (h : Cycles x) (m : Match x u i) (l : i<width) (v : Drive x)
    (g : t<48) (d : j≤18) :
    (cell u t j).testBit i=run x t (20-↑j) := by
  induction t generalizing j with
  | zero =>
    by_cases e : j=18
    · subst j
      exact (top u 0 l).trans (v _ g).symm
    exact initial h m l (by omega)
  | succ t ih =>
    by_cases e : j=18
    · subst j
      exact (top u _ l).trans (v _ g).symm
    by_cases q : j=0
    · subst j
      exact (right u _ l).trans (period h m g)
    rw [mid u t l (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega),
      ih (by omega) (by omega),run,step,localRule,
      show (20:Int)-↑(j+1:Nat)=20-↑j-1 by omega,show (20:Int)-↑(j-1:Nat)=20-↑j+1 by omega]

end Rule30.Quick.Stop.Free.Port.Lag20
