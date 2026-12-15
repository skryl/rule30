import Rule30.CompassGrowthCounterRaceChaseAlarm

/-!
A linear potential for the active part of the source table.
It bounds the number of decisions until the station can
certify either a stop or permanent detector silence.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
variable {p x y i : Nat}

def rank (c : State p) : Nat :=
  match c.pc with
  | .check _ => c.x+40*c.y+2
  | .first => 490*c.x+40*c.y+1
  | .down r => 490*c.x+40*c.y+38*r.val+1
  | .upX => 490*c.x+40*c.y+492
  | .boot _ => if c.x=0 then 1 else 44*c.x+40*c.y+421
  | .reload _ _ => 44*c.x+40*c.y+421
  | .upY _ _ => 44*c.x+40*c.y+463
  | .tune b r => 40*c.y+1+(if b then 0 else 41*(r.val+1))
  | _ => 0

theorem rankCheck (p x y i : Nat) :
    rank (Two.step (program p) (test p i x y))<rank (test p i x y) := by
  by_cases e : x=0 <;> by_cases f : (idx p i).val=p <;>
    simp [Two.step,test,program,e,f,rank] <;> omega

theorem rankDown (p : Nat) (b : i≤y) :
    rank (Two.step (program p) (drain p y i))<rank (drain p y i) := by
  have d (n : Nat) : rank (drain p y n)=490*(n/13)+40*(y-n)+38*(n%13)+1 := by
    by_cases e : n=0 <;> simp [drain,e,rank,phase]
  rw [down_step p y i b,d]
  by_cases f : i=y
  · subst i
    simp only [if_true,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
    by_cases h : y=0
    · subst y;exact Nat.zero_lt_succ _
    simp only [if_neg h]
    cases hit (phase y) <;>
      simp [Sum.back,h,done,rank] <;> split <;> omega
  rw [if_neg f]
  by_cases h : (i+1)%13=0
  · simp only [if_pos h,extra,rank];omega
  rw [if_neg h,d];omega

theorem rankCarry (p y i : Nat) (b : (i+1)%13=0) :
    rank (Two.step (program p) (extra p y i))<rank (extra p y i) := by
  rw [extra_step p y i b]
  simp [drain,extra,rank,phase];omega

theorem rankGive (p y i : Nat) :
    rank (Two.step (program p) (give p y i))<rank (give p y i) := by
  rw [give_step]
  simp [give,Sum.back,rank];omega

theorem rankBoot (p : Nat) (b : i<y/13) :
    rank (give p y i)<rank (Sum.back p y i) := by
  by_cases h : i=0
  · subst i
    simp [give,Sum.back,rank,show y/13≠0 by omega];omega
  simp [give,Sum.back,h,rank];omega

theorem cold : ∀ s : Fin 13, hit s=false → s.val≤10 := by decide +kernel

theorem rankFix (p : Nat) (h : 0<y/13) (q : hit (phase y)=false) :
    rank (Sum.tune p y 0)<rank (Sum.back p y (y/13)) := by
  have w := cold _ q
  have e : effect (phase y) (y/13) 0=y/13 := by unfold effect;split <;> omega
  simp only [Sum.back,if_neg (Nat.ne_of_gt h),Sum.tune,e,Nat.sub_self,Nat.sub_zero,adjustPC]
  by_cases b : width y=0
  · simp [b,rank]
  simp only [if_neg b,rank]
  by_cases r : borrow y=true
  · rw [if_pos r];omega
  have n : width y≤10 := by
    have g : ¬overflow (phase y) (phase (y/13)) := by
      simpa only [borrow,sign,decide_eq_true_eq] using r
    rw [width,count,if_neg g];exact w
  rw [if_neg r]
  have d : (idx 12 (width y-1)).val=width y-1 := Nat.min_eq_left (by omega)
  rw [d];omega

theorem rankBack (p : Nat) (b : i≤y/13) (q : hit (phase y)=false) :
    rank (Two.step (program p) (Sum.back p y i))<rank (Sum.back p y i) := by
  rw [back_step p b]
  by_cases g : i=y/13
  · subst i
    rw [if_pos rfl]
    by_cases h : y/13=0
    · simp [h,rank,bonus,Sum.back]
    rw [if_neg h];exact rankFix p (by omega) q
  rw [if_neg g];exact rankBoot p (by omega)

theorem rankTune (p y : Nat) (q : Bool) (r : Fin 13) :
    let c : State p := ⟨.tune q r,0,y⟩
    rank (Two.step (program p) c)<rank c := by
  have w : (idx 12 (r.val-1)).val=r.val-1 := Nat.min_eq_left (by omega)
  cases q <;> by_cases b : r.val=0 <;> by_cases h : y=0 <;>
    simp [Two.step,program,adjustPC,b,h,rank,w] <;> omega

theorem At.smaller {c : State p} {a : Pair} {e : Spare} {z : Row}
    (u : At p c a e z) (h : active c) :
    rank (Two.step (program p) c)<rank c := by
  cases u with
  | check x y i g b => exact rankCheck p _ _ _
  | down g i b => exact rankDown p b
  | upX g i b d => exact rankCarry p _ _ d
  | reload g r q i b => exact rankBack p b q
  | upY g r q i b => exact rankGive p _ _
  | tune g r q i b =>
    simp only [Sum.tune,adjustPC,if_neg (Nat.ne_of_gt (Nat.sub_pos_of_lt b))]
    exact rankTune _ _ _ _
  | stop _ _ _ => exact False.elim (h.1 rfl)
  | more _ => exact False.elim (h.2 rfl)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
