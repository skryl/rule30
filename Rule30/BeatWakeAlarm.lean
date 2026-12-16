import Rule30.BeatWakeBound

namespace Rule30.Coupler.Beat.Wake
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j p q : Int} {n t : Nat}

/-! Changing a finite set of cells on a quiet row always wakes
the receiver, even for a completely arbitrary shared east. -/

open MovingReel.Sand (Difference)
open ForwardLoom.Braid (view view_run)

theorem distinct (h : Ready x a) (g : Ready y a)
    (tail : ∀i>b,x i=y i) (z : x≠y) : By x a b ∨ By y a b := by
  obtain ⟨i,d⟩ := Difference.rightmost tail z
  have l : i≤b := Int.le_of_not_gt fun c=>d.1 (tail _ c)
  have r : a+2<i := Int.lt_of_not_ge fun c=>d.1 ((h i c).trans (g i c).symm)
  let t := sample a b
  have w := (d.move t).1
  by_cases q : run x t (i+t)=clock a t (i+t)
  · exact Or.inr (moment g (by omega) ⟨i+t,by omega,fun u=>w (q.trans u.symm)⟩)
  exact Or.inl (moment h (by omega) ⟨i+t,by omega,q⟩)

theorem modify (h : Ready x a) (g : Ready y a) (s : Sleep y a)
    (tail : ∀i>b,x i=y i) (z : x≠y) : By x a b := by
  rcases distinct h g tail z with r|⟨j,_,v⟩
  · exact r
  exact False.elim (s j v.1)

theorem finite (h : Ready x a) (w : ∀i>b,x i=clock a 0 i) (z : x≠clock a 0) :
    By x a b := modify h (pure a) (silent a) w z

theorem periodic (h : Ready x a) (l : 0<p)
    (tail : ∀i≥b,x (i+p)=x i) (z : x≠clock a 0) : By x a (b-1+80*p) := by
  have e : ∀j>b-1,x j=view x (80*p) j := by
    intro j m
    rw [view,Int.add_comm]
    exact (mult tail l (by omega : b≤j) 80).symm
  obtain ⟨i,f⟩ := Difference.rightmost e (fun d=>z (repeats h l d))
  have c : i≤b-1 := Int.le_of_not_gt fun r=>f.1 (e _ r)
  have s : a+2<i+80*p := by
    apply Int.lt_of_not_ge
    intro q
    apply f.1
    rw [view,h i (by omega),h _ (by omega)]
    exact same (by omega)
  let t := sample a (b-1+80*p)
  apply moment h (by omega)
  have r := (f.move t).1
  rw [view_run,view] at r
  by_cases w : run x t (i+t)=clock a t (i+t)
  · refine ⟨80*p+(i+t),by omega,fun v=>r ?_⟩
    rw [w,v,clock,clock]
    exact same (by omega)
  exact ⟨i+t,by omega,w⟩

theorem uniqueQuiet (h : Ready x a) (g : Ready y a)
    (s : Sleep x a) (r : Sleep y a) (tail : ∀i>b,x i=y i) : x=y := by
  apply Classical.byContradiction
  intro e
  obtain ⟨t,_,u⟩ := modify h g r tail e
  exact s t u.1

/-- If the alarm were exact on a family with a common eastern tail,
all live programs would have the very same initial row. -/
theorem live {P : Type} (seed : P → Row) (halts : P → Prop)
    (west : ∀p,Ready (seed p) a)
    (east : ∀p q,∃b : Int,∀i>b,seed p i=seed q i)
    (iffAlarm : ∀p,(∃t,Pair (seed p) (a-1) t) ↔ halts p)
    (u v : P) (gu : ¬halts u) (gv : ¬halts v) : seed u=seed v := by
  obtain ⟨_,f⟩ := east u v
  exact uniqueQuiet (west u) (west v)
    (fun t q=>gu ((iffAlarm u).mp ⟨t,q⟩)) (fun t q=>gv ((iffAlarm v).mp ⟨t,q⟩)) f

end Rule30.Coupler.Beat.Wake
